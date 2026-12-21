/-
Copyright the contributors of this file.
Licensed under the Apache License, Version 2.0 (see LICENSE). This module imports a declaration of
google-deepmind/formal-conjectures (Copyright the Formal Conjectures Authors), pinned to a commit in
`lakefile.toml`; that declaration is Apache-2.0 (see NOTICE).
-/
import FormalConjectures.ErdosProblems.«236»

/-!
# Pinned upstream file

Importing the pinned upstream problem file makes Lake build it, so that `scripts/upstream_audit.py` can load
it. This module declares nothing and imports no module of this library: upstream's `Erdos236.f` and the
library's `Erdos236.f` share a name, and Lean refuses a module that imports two declarations of the same
constant.
-/
