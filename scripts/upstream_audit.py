#!/usr/bin/env python3
"""Kernel check of the link between this library's statement of Erdős Problem #236 and the pinned upstream
file `FormalConjectures/ErdosProblems/236.lean` (commit in `lakefile.toml`).

Upstream's `Erdos236.f` and the library's `Erdos236.f` share a name, and Lean refuses to import two
modules that declare the same constant, so the comparison cannot be made inside a module. This script
runs `scripts/lean/UpstreamAudit.lean` with the toolchain's own `lean`, as `scripts/lean_gate.py` runs its
axiom audit: both environments are loaded as data and the kernel compares

* upstream's `Erdos236.f` with the library's `Erdos236.f` (types, universe parameters, values),
* the type of upstream's `Erdos236.erdos_236` with `Erdos236.UpstreamCheck.upstreamStatement`,
* and, as controls that must NOT compare equal, two planted misreadings
  (`Erdos236.UpstreamCheck.controlMisreadF`, `Erdos236.UpstreamCheck.controlMisreadStatement`).

Every audited upstream name must be declared in the pinned module, and every constant the upstream
expressions mention must be the same declaration in both environments (non-shadowing), except the
audited names themselves.

It needs the built module `Erdos236.UpstreamPinned` (which imports the upstream file). Exit 0 when every
comparison has the required outcome and the audit output is complete.

`--self-test` checks the harness twice: with altered lists of audit lines (each must be rejected), and
with real audit runs on planted mis-mappings (a misreading offered as the library definition, as the
library statement, a mis-mapped local name, and an equal pair offered as a control), each of which must
make the Lean audit itself exit 1 with the expected failure line.
"""
import pathlib
import secrets
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import lean_gate  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
UPSTREAM = "FormalConjectures.ErdosProblems.«236»"
LOCAL = ["Erdos236.UpstreamCheck"]
DEFS = ["Erdos236.f:Erdos236.f"]
STMTS = ["Erdos236.erdos_236:Erdos236.UpstreamCheck.upstreamStatement"]
CONTROLS = ["Erdos236.f:Erdos236.UpstreamCheck.controlMisreadF",
            "Erdos236.erdos_236:Erdos236.UpstreamCheck.controlMisreadStatement"]
KINDS = {"Erdos236.f": "def", "Erdos236.erdos_236": "theorem"}
# audit lines required for a passing run: (tag, upstream name) -> also the local name?
PER_DEF = ["KIND", "MODULE", "TYPE OK", "DEFEQ OK", "SHADOW OK"]
PER_STMT = ["KIND", "MODULE", "DEFEQ OK", "SHADOW OK"]


def good_rows():
    """The audit lines of a passing run."""
    rows = []
    for pair in DEFS:
        up, local = pair.split(":")
        rows += [["KIND", up, KINDS[up]], ["MODULE", up, UPSTREAM], ["TYPE OK", up, local],
                 ["DEFEQ OK", up, local], ["SHADOW OK", up, "1234"]]
    for pair in STMTS:
        up, local = pair.split(":")
        rows += [["KIND", up, KINDS[up]], ["MODULE", up, UPSTREAM], ["DEFEQ OK", up, local],
                 ["SHADOW OK", up, "56"]]
    for pair in CONTROLS:
        up, local = pair.split(":")
        rows.append(["CONTROL OK", up, local, "not defeq"])
    return rows


def judge(rows, defs=DEFS, stmts=STMTS, controls=CONTROLS, quiet=False):
    """Problems of a list of audit lines: each expected line exactly once, no FAIL line."""
    problems = []

    def need(*prefix):
        hits = [row for row in rows if tuple(row[:len(prefix)]) == prefix]
        if len(hits) != 1:
            problems.append("expected exactly one line %r, got %d" % (prefix, len(hits)))
            return []
        return hits[0]

    for pair, tags in [(p, PER_DEF) for p in defs] + [(p, PER_STMT) for p in stmts]:
        up, local = pair.split(":")
        kind = need("KIND", up)
        if kind and kind[2] != KINDS.get(up, kind[2] if len(kind) > 2 else None):
            problems.append("%s is a %s" % (up, kind[2]))
        module = need("MODULE", up)
        if module and module[2] != UPSTREAM:
            problems.append("%s is declared in %s" % (up, module[2]))
        for tag in tags:
            if tag in ("KIND", "MODULE"):
                continue
            row = need(tag, up, local) if tag != "SHADOW OK" else need(tag, up)
            if tag == "SHADOW OK" and row and (len(row) < 3 or not row[2].isdigit() or int(row[2]) == 0):
                problems.append("non-shadowing checked no constant for %s" % up)
    for pair in controls:
        up, local = pair.split(":")
        need("CONTROL OK", up, local)
    for row in rows:
        if row and row[0] == "FAIL":
            problems.append(" ".join(row[1:]))
    if not quiet:
        for row in rows:
            if row and row[0] not in ("FAIL", "NOTE"):
                print("PASS upstream %s %s" % (row[0].lower(), " ".join(row[1:])))
        for row in rows:
            if row and row[0] == "NOTE":
                print("note upstream %s" % " ".join(row[1:]))
    return problems


def run_audit(tc, defs, stmts, controls):
    """One run of the Lean audit: (exit code, audit rows, raw output)."""
    nonce = secrets.token_hex(8)
    cmd = [tc.lean, "--run", str(ROOT / "scripts" / "lean" / "UpstreamAudit.lean"), "--nonce", nonce,
           "--path", tc.env.get("LEAN_PATH", ""), "--upstream", UPSTREAM, "--local", ",".join(LOCAL)]
    for pair in defs:
        cmd += ["--def", pair]
    for pair in stmts:
        cmd += ["--stmt", pair]
    for pair in controls:
        cmd += ["--notdefeq", pair]
    rc, out = lean_gate.run(cmd, str(ROOT), 1800, env=tc.plain_env())
    rows = [line.split("\t")[1:] for line in out.splitlines() if line.startswith(nonce + "\t")]
    return rc, rows, out


def replace_row(rows, prefix, replacement):
    return [replacement if row[0] == prefix[0] and row[1] == prefix[1] else row for row in rows]


def self_test(tc):
    """Planted harness failures: each altered list of audit lines, and each planted real mis-mapping,
    must be rejected."""
    ok = True
    cases = [
        ("no audit lines", []),
        ("a definition that does not compare equal",
         replace_row(good_rows(), ["DEFEQ OK", "Erdos236.f"], ["DEFEQ FAIL", "Erdos236.f", "Erdos236.f"])),
        ("a control that compares equal",
         replace_row(good_rows(), ["CONTROL OK", "Erdos236.f"],
                     ["CONTROL FAIL", "Erdos236.f", "Erdos236.UpstreamCheck.controlMisreadF"])),
        ("the statement declared in another module",
         replace_row(good_rows(), ["MODULE", "Erdos236.erdos_236"], ["MODULE", "Erdos236.erdos_236", UPSTREAM + ".other"])),
        ("a shadowed constant",
         good_rows() + [["FAIL", "List.range, used by Erdos236.f, is not the same declaration upstream and in the library"]]),
        ("a duplicated line", good_rows() + [["DEFEQ OK", "Erdos236.f", "Erdos236.f"]]),
    ]
    good = not judge(good_rows(), quiet=True)
    print("%s self-test %-52s %s" % ("PASS" if good else "FAIL", "the passing list of audit lines", "accepted" if good else "REJECTED"))
    ok &= good
    for name, rows in cases:
        problems = judge(rows, quiet=True)
        rejected = bool(problems)
        print("%s self-test %-52s %s" % ("PASS" if rejected else "FAIL", name,
                                         "rejected: " + problems[0][:90] if rejected else "NOT rejected"))
        ok &= rejected
    if tc is None:
        return ok
    # real audit runs on planted mis-mappings: the Lean audit itself must exit 1 with the expected line
    planted = [
        ("a misreading offered as the library definition", [DEFS[0].split(":")[0] + ":" + CONTROLS[0].split(":")[1]], [], [],
         ["DEFEQ FAIL", "Erdos236.f", "Erdos236.UpstreamCheck.controlMisreadF"]),
        ("a misreading offered as the library statement", [], [STMTS[0].split(":")[0] + ":" + CONTROLS[1].split(":")[1]], [],
         ["DEFEQ FAIL", "Erdos236.erdos_236", "Erdos236.UpstreamCheck.controlMisreadStatement"]),
        ("a mis-mapped local name for the statement", [], ["Erdos236.erdos_236:Erdos236.f"], [],
         ["DEFEQ FAIL", "Erdos236.erdos_236", "Erdos236.f"]),
        ("a non-definition offered as the library definition", ["Erdos236.f:Erdos236.UpstreamPinned"], [], [],
         ["FAIL", "Erdos236.f is not an upstream definition or Erdos236.UpstreamPinned is not a library definition"]),
        ("an equal pair offered as a control", [], [], [DEFS[0]],
         ["CONTROL FAIL", "Erdos236.f", "Erdos236.f"]),
    ]
    for name, defs, stmts, controls, expected in planted:
        rc, rows, out = run_audit(tc, defs, stmts, controls)
        found = any(row[:len(expected)] == expected for row in rows)
        rejected = rc == 1 and found
        print("%s self-test %-52s %s" % ("PASS" if rejected else "FAIL", name,
                                         ("rejected: audit exit 1, " + " ".join(expected)[:70]) if rejected
                                         else "NOT rejected (exit %d)" % rc))
        if not rejected:
            print(out.strip()[-600:])
        ok &= rejected
    return ok


def main():
    lake = lean_gate.find_lake()
    if not lake:
        print("FAIL upstream audit: no lake (PATH, LEAN_GATE_LAKE, ELAN_HOME, ~/.elan)")
        return 1
    tc = lean_gate.Toolchain(lake, str(ROOT), 600)
    if not tc.ok:
        print("FAIL upstream audit: " + tc.why)
        return 1
    if "--self-test" in sys.argv:
        ok = self_test(tc)
        print("UPSTREAM AUDIT SELF-TEST:", "PASS" if ok else "FAIL")
        return 0 if ok else 1
    rc, rows, out = run_audit(tc, DEFS, STMTS, CONTROLS)
    problems = judge(rows) if rc in (0, 1) else []
    if rc != 0 or problems:
        for problem in problems:
            print("FAIL upstream audit: " + problem)
        print("FAIL upstream audit (exit %d): %s" % (rc, out.strip()[-1500:]))
    print("UPSTREAM AUDIT:", "PASS" if rc == 0 and not problems else "FAIL")
    return 0 if rc == 0 and not problems else 1


if __name__ == "__main__":
    sys.exit(main())
