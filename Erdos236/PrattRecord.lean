import Erdos236.PrattCore

/-!
# Pure-Kernel Record High-Multiplicity Witness (`f(397765703540370165) = 26`)

Certifies in pure Lean kernel arithmetic (zero `native_decide`) that
`recordN = 397765703540370165 > 10 ^ 9` satisfies `Erdos236.f recordN = 26`,
strictly exceeding the exhaustive range maximum `max_{n ≤ 10^9} f(n) = 19`
reported at `erdosproblemaday.com/report/236`.
-/

namespace Erdos236

section RecordCert
set_option maxRecDepth 4096

/-- Record high-multiplicity integer `3966541 * (3·5·7·11·13·17·19·23·29·31)`. -/
def recordN : ℕ := 397765703540370165

/-- Verified exact multiplicity `f(recordN) = 26`. -/
def recordF : ℕ := 26

private def entry_0 : ReprEntry := .comp 2
private def entry_1 : ReprEntry := .comp 463
private def entry_2 : ReprEntry := .comp 311
private def entry_3 : ReprEntry := .comp 223
private def entry_4 : ReprEntry := .prime (.node 397765703540370149 2 (.cons (.small 2) 2 (.cons (.small 17) 1 (.cons (.small 37) 1 (.cons (.node 1599253 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.node 133271 13 (.cons (.small 2) 1 (.cons (.small 5) 1 (.cons (.node 13327 3 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.node 2221 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 37) 1 .nil))))) 1 .nil)))) 1 .nil)))) 1 .nil)))) 1 (.cons (.node 98855201 3 (.cons (.small 2) 5 (.cons (.small 5) 2 (.cons (.small 29) 1 (.cons (.node 4261 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 71) 1 .nil))))) 1 .nil))))) 1 .nil))))))
private def entry_5 : ReprEntry := .prime (.node 397765703540370133 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 11) 1 (.cons (.node 6938011 2 (.cons (.small 2) 1 (.cons (.small 3) 2 (.cons (.small 5) 1 (.cons (.small 127) 1 (.cons (.small 607) 1 .nil)))))) 1 (.cons (.node 144776197 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.node 4021561 19 (.cons (.small 2) 3 (.cons (.small 3) 2 (.cons (.small 5) 1 (.cons (.node 11171 2 (.cons (.small 2) 1 (.cons (.small 5) 1 (.cons (.node 1117 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 31) 1 .nil)))) 1 .nil)))) 1 .nil))))) 1 .nil)))) 1 .nil))))))
private def entry_6 : ReprEntry := .prime (.node 397765703540370101 10 (.cons (.small 2) 2 (.cons (.small 5) 2 (.cons (.small 13) 1 (.cons (.node 305973618107977 10 (.cons (.small 2) 3 (.cons (.small 3) 2 (.cons (.small 7) 2 (.cons (.small 13) 2 (.cons (.node 8669 2 (.cons (.small 2) 2 (.cons (.small 11) 1 (.cons (.small 197) 1 .nil)))) 1 (.cons (.node 59197 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.node 4933 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 137) 1 .nil)))) 1 .nil)))) 1 .nil))))))) 1 .nil)))))
private def entry_7 : ReprEntry := .comp 37
private def entry_8 : ReprEntry := .comp 23801
private def entry_9 : ReprEntry := .comp 113
private def entry_10 : ReprEntry := .comp 47
private def entry_11 : ReprEntry := .prime (.node 397765703540368117 5 (.cons (.small 2) 2 (.cons (.small 3) 4 (.cons (.small 43) 1 (.cons (.small 241) 1 (.cons (.small 271) 1 (.cons (.node 1583 5 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.small 113) 1 .nil)))) 1 (.cons (.node 276151 6 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 5) 2 (.cons (.small 7) 1 (.cons (.small 263) 1 .nil)))))) 1 .nil))))))))
private def entry_12 : ReprEntry := .prime (.node 397765703540366069 2 (.cons (.small 2) 2 (.cons (.small 17) 1 (.cons (.node 289181 2 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.small 19) 1 (.cons (.small 761) 1 .nil))))) 1 (.cons (.node 20227800721 11 (.cons (.small 2) 4 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 59) 1 (.cons (.small 859) 1 (.cons (.node 1663 3 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 277) 1 .nil)))) 1 .nil))))))) 1 .nil)))))
private def entry_13 : ReprEntry := .prime (.node 397765703540361973 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 617) 1 (.cons (.small 947) 1 (.cons (.node 5869 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 163) 1 .nil)))) 1 (.cons (.node 9666001 17 (.cons (.small 2) 4 (.cons (.small 3) 3 (.cons (.small 5) 3 (.cons (.small 179) 1 .nil))))) 1 .nil)))))))
private def entry_14 : ReprEntry := .comp 200843
private def entry_15 : ReprEntry := .prime (.node 397765703540337397 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 11) 1 (.cons (.node 255049 13 (.cons (.small 2) 3 (.cons (.small 3) 1 (.cons (.node 10627 5 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 7) 1 (.cons (.small 11) 1 (.cons (.small 23) 1 .nil)))))) 1 .nil)))) 1 (.cons (.node 11814892597 6 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 13) 1 (.cons (.node 1783 10 (.cons (.small 2) 1 (.cons (.small 3) 4 (.cons (.small 11) 1 .nil)))) 1 (.cons (.node 14159 13 (.cons (.small 2) 1 (.cons (.node 7079 7 (.cons (.small 2) 1 (.cons (.node 3539 2 (.cons (.small 2) 1 (.cons (.small 29) 1 (.cons (.small 61) 1 .nil)))) 1 .nil))) 1 .nil))) 1 .nil)))))) 1 .nil))))))
private def entry_16 : ReprEntry := .prime (.node 397765703540304629 2 (.cons (.small 2) 2 (.cons (.small 59) 1 (.cons (.small 937) 1 (.cons (.node 76607 5 (.cons (.small 2) 1 (.cons (.node 38303 5 (.cons (.small 2) 1 (.cons (.small 11) 1 (.cons (.node 1741 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 29) 1 .nil))))) 1 .nil)))) 1 .nil))) 1 (.cons (.node 23480497 5 (.cons (.small 2) 4 (.cons (.small 3) 3 (.cons (.small 13) 1 (.cons (.small 37) 1 (.cons (.small 113) 1 .nil)))))) 1 .nil))))))
private def entry_17 : ReprEntry := .comp 131
private def entry_18 : ReprEntry := .comp 26339
private def entry_19 : ReprEntry := .prime (.node 397765703539845877 5 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 709) 1 (.cons (.node 991817 3 (.cons (.small 2) 3 (.cons (.small 7) 1 (.cons (.small 89) 1 (.cons (.small 199) 1 .nil))))) 1 (.cons (.node 47137691 2 (.cons (.small 2) 1 (.cons (.small 5) 1 (.cons (.node 4713769 13 (.cons (.small 2) 3 (.cons (.small 3) 3 (.cons (.small 139) 1 (.cons (.small 157) 1 .nil))))) 1 .nil)))) 1 .nil))))))
private def entry_20 : ReprEntry := .comp 421
private def entry_21 : ReprEntry := .comp 8093
private def entry_22 : ReprEntry := .comp 157
private def entry_23 : ReprEntry := .comp 59
private def entry_24 : ReprEntry := .comp 557
private def entry_25 : ReprEntry := .comp 311123
private def entry_26 : ReprEntry := .prime (.node 397765703473261301 2 (.cons (.small 2) 2 (.cons (.small 5) 2 (.cons (.node 9419 2 (.cons (.small 2) 1 (.cons (.small 17) 1 (.cons (.small 277) 1 .nil)))) 1 (.cons (.node 422301415727 5 (.cons (.small 2) 1 (.cons (.small 59) 1 (.cons (.node 3578825557 7 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.node 9677 2 (.cons (.small 2) 2 (.cons (.small 41) 1 (.cons (.small 59) 1 .nil)))) 1 (.cons (.node 10273 10 (.cons (.small 2) 5 (.cons (.small 3) 1 (.cons (.small 107) 1 .nil)))) 1 .nil))))) 1 .nil)))) 1 .nil)))))
private def entry_27 : ReprEntry := .comp 6143
private def entry_28 : ReprEntry := .comp 9029
private def entry_29 : ReprEntry := .prime (.node 397765703003499253 2 (.cons (.small 2) 2 (.cons (.small 3) 3 (.cons (.node 3683015768550919 3 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.node 613835961425153 3 (.cons (.small 2) 8 (.cons (.small 43) 1 (.cons (.node 6947 2 (.cons (.small 2) 1 (.cons (.small 23) 1 (.cons (.small 151) 1 .nil)))) 1 (.cons (.node 8026877 2 (.cons (.small 2) 2 (.cons (.small 11) 1 (.cons (.small 13) 1 (.cons (.node 14033 3 (.cons (.small 2) 4 (.cons (.small 877) 1 .nil))) 1 .nil))))) 1 .nil))))) 1 .nil)))) 1 .nil))))
private def entry_30 : ReprEntry := .prime (.node 397765702466628341 3 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.small 13) 1 (.cons (.node 9479 7 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.small 677) 1 .nil)))) 1 (.cons (.node 161395514971 10 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 151) 1 (.cons (.node 35628149 2 (.cons (.small 2) 2 (.cons (.small 61) 1 (.cons (.small 151) 1 (.cons (.small 967) 1 .nil))))) 1 .nil)))))) 1 .nil))))))
private def entry_31 : ReprEntry := .prime (.node 397765701392886517 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.node 1193 3 (.cons (.small 2) 3 (.cons (.small 149) 1 .nil))) 1 (.cons (.node 9127 3 (.cons (.small 2) 1 (.cons (.small 3) 3 (.cons (.small 13) 2 .nil)))) 1 (.cons (.node 3044230913 3 (.cons (.small 2) 8 (.cons (.small 823) 1 (.cons (.node 14449 22 (.cons (.small 2) 4 (.cons (.small 3) 1 (.cons (.small 7) 1 (.cons (.small 43) 1 .nil))))) 1 .nil)))) 1 .nil))))))
private def entry_32 : ReprEntry := .comp 97
private def entry_33 : ReprEntry := .comp 47
private def entry_34 : ReprEntry := .comp 383483
private def entry_35 : ReprEntry := .prime (.node 397765669180631797 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 11) 1 (.cons (.small 83) 1 (.cons (.small 241) 1 (.cons (.node 1129 11 (.cons (.small 2) 3 (.cons (.small 3) 1 (.cons (.small 47) 1 .nil)))) 1 (.cons (.node 44477773 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.node 1163 5 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.small 83) 1 .nil)))) 1 (.cons (.node 3187 2 (.cons (.small 2) 1 (.cons (.small 3) 3 (.cons (.small 59) 1 .nil)))) 1 .nil))))) 1 .nil))))))))
private def entry_36 : ReprEntry := .prime (.node 397765634820893429 2 (.cons (.small 2) 2 (.cons (.small 17) 1 (.cons (.node 2593 7 (.cons (.small 2) 5 (.cons (.small 3) 4 .nil))) 1 (.cons (.node 214021 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 5) 1 (.cons (.small 29) 1 (.cons (.small 41) 1 .nil)))))) 1 (.cons (.node 10540457 3 (.cons (.small 2) 3 (.cons (.small 29) 1 (.cons (.node 45433 7 (.cons (.small 2) 3 (.cons (.small 3) 2 (.cons (.small 631) 1 .nil)))) 1 .nil)))) 1 .nil))))))
private def entry_37 : ReprEntry := .comp 113
private def entry_38 : ReprEntry := .comp 58921
private def entry_39 : ReprEntry := .prime (.node 397765153784556277 5 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 43) 1 (.cons (.node 9209 3 (.cons (.small 2) 3 (.cons (.node 1151 17 (.cons (.small 2) 1 (.cons (.small 5) 2 (.cons (.small 23) 1 .nil)))) 1 .nil))) 1 (.cons (.node 83707536229 10 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 37) 1 (.cons (.small 53) 1 (.cons (.small 281) 1 (.cons (.node 12659 2 (.cons (.small 2) 1 (.cons (.node 6329 3 (.cons (.small 2) 3 (.cons (.small 7) 1 (.cons (.small 113) 1 .nil)))) 1 .nil))) 1 .nil))))))) 1 .nil))))))
private def entry_40 : ReprEntry := .comp 223
private def entry_41 : ReprEntry := .comp 67
private def entry_42 : ReprEntry := .prime (.node 397761305493859061 2 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.small 13) 1 (.cons (.small 29) 1 (.cons (.node 136027 2 (.cons (.small 2) 1 (.cons (.small 3) 3 (.cons (.small 11) 1 (.cons (.small 229) 1 .nil))))) 1 (.cons (.node 387816307 2 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 149) 1 (.cons (.small 373) 1 (.cons (.node 1163 5 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.small 83) 1 .nil)))) 1 .nil)))))) 1 .nil)))))))
private def entry_43 : ReprEntry := .comp 37
private def entry_44 : ReprEntry := .comp 53
private def entry_45 : ReprEntry := .prime (.node 397730519168281333 5 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 11) 1 (.cons (.small 19) 1 (.cons (.node 153521 6 (.cons (.small 2) 4 (.cons (.small 5) 1 (.cons (.small 19) 1 (.cons (.small 101) 1 .nil))))) 1 (.cons (.node 1032983999 11 (.cons (.small 2) 1 (.cons (.node 4229 2 (.cons (.small 2) 2 (.cons (.small 7) 1 (.cons (.small 151) 1 .nil)))) 1 (.cons (.node 122131 15 (.cons (.small 2) 1 (.cons (.small 3) 2 (.cons (.small 5) 1 (.cons (.small 23) 1 (.cons (.small 59) 1 .nil)))))) 1 .nil)))) 1 .nil)))))))
private def entry_46 : ReprEntry := .prime (.node 397695334796192501 2 (.cons (.small 2) 2 (.cons (.small 5) 4 (.cons (.node 159078133918477 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.node 1181 7 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.small 59) 1 .nil)))) 1 (.cons (.node 3741606311 7 (.cons (.small 2) 1 (.cons (.small 5) 1 (.cons (.small 13) 1 (.cons (.node 28781587 2 (.cons (.small 2) 1 (.cons (.small 3) 2 (.cons (.node 1087 3 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 181) 1 .nil)))) 1 (.cons (.node 1471 6 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 7) 2 .nil))))) 1 .nil))))) 1 .nil))))) 1 .nil))))) 1 .nil))))
private def entry_47 : ReprEntry := .comp 241
private def entry_48 : ReprEntry := .prime (.node 397484228563659509 2 (.cons (.small 2) 2 (.cons (.node 278051 2 (.cons (.small 2) 1 (.cons (.small 5) 2 (.cons (.small 67) 1 (.cons (.small 83) 1 .nil))))) 1 (.cons (.node 357384282527 5 (.cons (.small 2) 1 (.cons (.small 137) 1 (.cons (.node 1304322199 3 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 131) 1 (.cons (.node 1659443 2 (.cons (.small 2) 1 (.cons (.node 829721 6 (.cons (.small 2) 3 (.cons (.small 5) 1 (.cons (.node 20743 5 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.node 3457 7 (.cons (.small 2) 7 (.cons (.small 3) 3 .nil))) 1 .nil)))) 1 .nil)))) 1 .nil))) 1 .nil))))) 1 .nil)))) 1 .nil))))
private def entry_49 : ReprEntry := .comp 167
private def entry_50 : ReprEntry := .prime (.node 396639803633527541 3 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.node 10729 7 (.cons (.small 2) 3 (.cons (.small 3) 2 (.cons (.small 149) 1 .nil)))) 1 (.cons (.node 17123 2 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.node 1223 5 (.cons (.small 2) 1 (.cons (.small 13) 1 (.cons (.small 47) 1 .nil)))) 1 .nil)))) 1 (.cons (.node 107951131 12 (.cons (.small 2) 1 (.cons (.small 3) 4 (.cons (.small 5) 1 (.cons (.small 7) 1 (.cons (.small 79) 1 (.cons (.small 241) 1 .nil))))))) 1 .nil))))))
private def entry_51 : ReprEntry := .prime (.node 395513903726684917 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.node 32959491977223743 5 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.node 14462641 11 (.cons (.small 2) 4 (.cons (.small 3) 2 (.cons (.small 5) 1 (.cons (.small 53) 1 (.cons (.small 379) 1 .nil)))))) 1 (.cons (.node 162781433 3 (.cons (.small 2) 3 (.cons (.small 11) 1 (.cons (.small 773) 1 (.cons (.node 2393 3 (.cons (.small 2) 3 (.cons (.small 13) 1 (.cons (.small 23) 1 .nil)))) 1 .nil))))) 1 .nil))))) 1 .nil))))
private def entry_52 : ReprEntry := .comp 139
private def entry_53 : ReprEntry := .comp 6802573
private def entry_54 : ReprEntry := .prime (.node 379751305030888181 3 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.small 13) 1 (.cons (.small 757) 1 (.cons (.node 1453 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 11) 2 .nil)))) 1 (.cons (.node 1327897133 2 (.cons (.small 2) 2 (.cons (.small 17) 1 (.cons (.node 19527899 2 (.cons (.small 2) 1 (.cons (.small 13) 1 (.cons (.small 401) 1 (.cons (.node 1873 10 (.cons (.small 2) 4 (.cons (.small 3) 2 (.cons (.small 13) 1 .nil)))) 1 .nil))))) 1 .nil)))) 1 .nil)))))))
private def entry_55 : ReprEntry := .prime (.node 361736906521406197 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 11) 1 (.cons (.small 131) 1 (.cons (.node 3019 2 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 503) 1 .nil)))) 1 (.cons (.node 6929222077 2 (.cons (.small 2) 2 (.cons (.small 3) 2 (.cons (.small 7) 1 (.cons (.small 263) 1 (.cons (.node 104551 3 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 5) 2 (.cons (.small 17) 1 (.cons (.small 41) 1 .nil)))))) 1 .nil)))))) 1 .nil)))))))
private def entry_56 : ReprEntry := .comp 47
private def entry_57 : ReprEntry := .prime (.node 253650515464514293 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.node 2999 17 (.cons (.small 2) 1 (.cons (.node 1499 2 (.cons (.small 2) 1 (.cons (.small 7) 1 (.cons (.small 107) 1 .nil)))) 1 .nil))) 1 (.cons (.node 8963 2 (.cons (.small 2) 1 (.cons (.node 4481 3 (.cons (.small 2) 7 (.cons (.small 5) 1 (.cons (.small 7) 1 .nil)))) 1 .nil))) 1 (.cons (.node 786365843 2 (.cons (.small 2) 1 (.cons (.small 79) 1 (.cons (.node 4976999 11 (.cons (.small 2) 1 (.cons (.small 13) 1 (.cons (.small 107) 1 (.cons (.node 1789 6 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 149) 1 .nil)))) 1 .nil))))) 1 .nil)))) 1 .nil))))))
private def entry_58 : ReprEntry := .prime (.node 109535327388658421 2 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.node 257861 10 (.cons (.small 2) 2 (.cons (.small 5) 1 (.cons (.node 12893 3 (.cons (.small 2) 2 (.cons (.small 11) 1 (.cons (.small 293) 1 .nil)))) 1 .nil)))) 1 (.cons (.node 21239219461 2 (.cons (.small 2) 2 (.cons (.small 3) 1 (.cons (.small 5) 1 (.cons (.small 139) 1 (.cons (.node 2546669 2 (.cons (.small 2) 2 (.cons (.small 17) 2 (.cons (.node 2203 5 (.cons (.small 2) 1 (.cons (.small 3) 1 (.cons (.small 367) 1 .nil)))) 1 .nil)))) 1 .nil)))))) 1 .nil)))))

private def recordEntries : List ReprEntry := [entry_0, entry_1, entry_2, entry_3, entry_4, entry_5, entry_6, entry_7, entry_8, entry_9, entry_10, entry_11, entry_12, entry_13, entry_14, entry_15, entry_16, entry_17, entry_18, entry_19, entry_20, entry_21, entry_22, entry_23, entry_24, entry_25, entry_26, entry_27, entry_28, entry_29, entry_30, entry_31, entry_32, entry_33, entry_34, entry_35, entry_36, entry_37, entry_38, entry_39, entry_40, entry_41, entry_42, entry_43, entry_44, entry_45, entry_46, entry_47, entry_48, entry_49, entry_50, entry_51, entry_52, entry_53, entry_54, entry_55, entry_56, entry_57, entry_58]

private lemma entry_0_ok : checkEntry recordN 0 entry_0 = true := rfl
private lemma entry_1_ok : checkEntry recordN 1 entry_1 = true := rfl
private lemma entry_2_ok : checkEntry recordN 2 entry_2 = true := rfl
private lemma entry_3_ok : checkEntry recordN 3 entry_3 = true := rfl
private lemma entry_4_ok : checkEntry recordN 4 entry_4 = true := rfl
private lemma entry_5_ok : checkEntry recordN 5 entry_5 = true := rfl
private lemma entry_6_ok : checkEntry recordN 6 entry_6 = true := rfl
private lemma entry_7_ok : checkEntry recordN 7 entry_7 = true := rfl
private lemma entry_8_ok : checkEntry recordN 8 entry_8 = true := rfl
private lemma entry_9_ok : checkEntry recordN 9 entry_9 = true := rfl
private lemma entry_10_ok : checkEntry recordN 10 entry_10 = true := rfl
private lemma entry_11_ok : checkEntry recordN 11 entry_11 = true := rfl
private lemma entry_12_ok : checkEntry recordN 12 entry_12 = true := rfl
private lemma entry_13_ok : checkEntry recordN 13 entry_13 = true := rfl
private lemma entry_14_ok : checkEntry recordN 14 entry_14 = true := rfl
private lemma entry_15_ok : checkEntry recordN 15 entry_15 = true := rfl
private lemma entry_16_ok : checkEntry recordN 16 entry_16 = true := rfl
private lemma entry_17_ok : checkEntry recordN 17 entry_17 = true := rfl
private lemma entry_18_ok : checkEntry recordN 18 entry_18 = true := rfl
private lemma entry_19_ok : checkEntry recordN 19 entry_19 = true := rfl
private lemma entry_20_ok : checkEntry recordN 20 entry_20 = true := rfl
private lemma entry_21_ok : checkEntry recordN 21 entry_21 = true := rfl
private lemma entry_22_ok : checkEntry recordN 22 entry_22 = true := rfl
private lemma entry_23_ok : checkEntry recordN 23 entry_23 = true := rfl
private lemma entry_24_ok : checkEntry recordN 24 entry_24 = true := rfl
private lemma entry_25_ok : checkEntry recordN 25 entry_25 = true := rfl
private lemma entry_26_ok : checkEntry recordN 26 entry_26 = true := rfl
private lemma entry_27_ok : checkEntry recordN 27 entry_27 = true := rfl
private lemma entry_28_ok : checkEntry recordN 28 entry_28 = true := rfl
private lemma entry_29_ok : checkEntry recordN 29 entry_29 = true := rfl
private lemma entry_30_ok : checkEntry recordN 30 entry_30 = true := rfl
private lemma entry_31_ok : checkEntry recordN 31 entry_31 = true := rfl
private lemma entry_32_ok : checkEntry recordN 32 entry_32 = true := rfl
private lemma entry_33_ok : checkEntry recordN 33 entry_33 = true := rfl
private lemma entry_34_ok : checkEntry recordN 34 entry_34 = true := rfl
private lemma entry_35_ok : checkEntry recordN 35 entry_35 = true := rfl
private lemma entry_36_ok : checkEntry recordN 36 entry_36 = true := rfl
private lemma entry_37_ok : checkEntry recordN 37 entry_37 = true := rfl
private lemma entry_38_ok : checkEntry recordN 38 entry_38 = true := rfl
private lemma entry_39_ok : checkEntry recordN 39 entry_39 = true := rfl
private lemma entry_40_ok : checkEntry recordN 40 entry_40 = true := rfl
private lemma entry_41_ok : checkEntry recordN 41 entry_41 = true := rfl
private lemma entry_42_ok : checkEntry recordN 42 entry_42 = true := rfl
private lemma entry_43_ok : checkEntry recordN 43 entry_43 = true := rfl
private lemma entry_44_ok : checkEntry recordN 44 entry_44 = true := rfl
private lemma entry_45_ok : checkEntry recordN 45 entry_45 = true := rfl
private lemma entry_46_ok : checkEntry recordN 46 entry_46 = true := rfl
private lemma entry_47_ok : checkEntry recordN 47 entry_47 = true := rfl
private lemma entry_48_ok : checkEntry recordN 48 entry_48 = true := rfl
private lemma entry_49_ok : checkEntry recordN 49 entry_49 = true := rfl
private lemma entry_50_ok : checkEntry recordN 50 entry_50 = true := rfl
private lemma entry_51_ok : checkEntry recordN 51 entry_51 = true := rfl
private lemma entry_52_ok : checkEntry recordN 52 entry_52 = true := rfl
private lemma entry_53_ok : checkEntry recordN 53 entry_53 = true := rfl
private lemma entry_54_ok : checkEntry recordN 54 entry_54 = true := rfl
private lemma entry_55_ok : checkEntry recordN 55 entry_55 = true := rfl
private lemma entry_56_ok : checkEntry recordN 56 entry_56 = true := rfl
private lemma entry_57_ok : checkEntry recordN 57 entry_57 = true := rfl
private lemma entry_58_ok : checkEntry recordN 58 entry_58 = true := rfl

private lemma recordEntries_ok : checkEntries recordN 0 recordEntries = true :=
  checkEntries_cons entry_0_ok <|
  checkEntries_cons entry_1_ok <|
  checkEntries_cons entry_2_ok <|
  checkEntries_cons entry_3_ok <|
  checkEntries_cons entry_4_ok <|
  checkEntries_cons entry_5_ok <|
  checkEntries_cons entry_6_ok <|
  checkEntries_cons entry_7_ok <|
  checkEntries_cons entry_8_ok <|
  checkEntries_cons entry_9_ok <|
  checkEntries_cons entry_10_ok <|
  checkEntries_cons entry_11_ok <|
  checkEntries_cons entry_12_ok <|
  checkEntries_cons entry_13_ok <|
  checkEntries_cons entry_14_ok <|
  checkEntries_cons entry_15_ok <|
  checkEntries_cons entry_16_ok <|
  checkEntries_cons entry_17_ok <|
  checkEntries_cons entry_18_ok <|
  checkEntries_cons entry_19_ok <|
  checkEntries_cons entry_20_ok <|
  checkEntries_cons entry_21_ok <|
  checkEntries_cons entry_22_ok <|
  checkEntries_cons entry_23_ok <|
  checkEntries_cons entry_24_ok <|
  checkEntries_cons entry_25_ok <|
  checkEntries_cons entry_26_ok <|
  checkEntries_cons entry_27_ok <|
  checkEntries_cons entry_28_ok <|
  checkEntries_cons entry_29_ok <|
  checkEntries_cons entry_30_ok <|
  checkEntries_cons entry_31_ok <|
  checkEntries_cons entry_32_ok <|
  checkEntries_cons entry_33_ok <|
  checkEntries_cons entry_34_ok <|
  checkEntries_cons entry_35_ok <|
  checkEntries_cons entry_36_ok <|
  checkEntries_cons entry_37_ok <|
  checkEntries_cons entry_38_ok <|
  checkEntries_cons entry_39_ok <|
  checkEntries_cons entry_40_ok <|
  checkEntries_cons entry_41_ok <|
  checkEntries_cons entry_42_ok <|
  checkEntries_cons entry_43_ok <|
  checkEntries_cons entry_44_ok <|
  checkEntries_cons entry_45_ok <|
  checkEntries_cons entry_46_ok <|
  checkEntries_cons entry_47_ok <|
  checkEntries_cons entry_48_ok <|
  checkEntries_cons entry_49_ok <|
  checkEntries_cons entry_50_ok <|
  checkEntries_cons entry_51_ok <|
  checkEntries_cons entry_52_ok <|
  checkEntries_cons entry_53_ok <|
  checkEntries_cons entry_54_ok <|
  checkEntries_cons entry_55_ok <|
  checkEntries_cons entry_56_ok <|
  checkEntries_cons entry_57_ok <|
  checkEntries_cons entry_58_ok rfl

/-- `recordN` exceeds `10 ^ 9`. -/
theorem recordN_gt_billion : 10 ^ 9 < recordN := by decide

/-- Exact pure-kernel certification: `Erdos236.f recordN = 26`. -/
theorem f_recordN_eq : f recordN = 26 := by
  have h := f_eq_countPrimes_of_checkEntries (n := recordN) (L := 58) (es := recordEntries)
    (by decide) (by decide) (by decide) recordEntries_ok
  have hc : countPrimes recordEntries = 26 := by decide
  omega

/-- Lower bound beating `max_{n ≤ 10^9} f(n) = 19`: `26 ≤ Erdos236.f recordN`. -/
theorem recordF_le_f_recordN : 26 ≤ f recordN := by
  rw [f_recordN_eq]

/-- Existential record witness strictly exceeding `max_{n ≤ 10^9} f(n) = 19`. -/
theorem exists_f_gt_nineteen : ∃ n : ℕ, 10 ^ 9 < n ∧ 19 < f n := by
  refine ⟨recordN, recordN_gt_billion, ?_⟩
  rw [f_recordN_eq]
  decide

end RecordCert

end Erdos236
