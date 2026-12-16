import StrangeBatch0
import StrangeBatch1
import StrangeBatch2
import StrangeBatch3
import StrangeBatch4
import StrangeBatch5
import StrangeBatch6
namespace StrangeThree
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def blocks : List (List Axis) := [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a41,a42,a43,a44,a45,a46,a47,a48,a49,a50,a51,a52,a53,a54,a55,a56,a57,a58,a59,a60,a61,a62,a63,a64,a65,a66,a67,a68,a69,a70,a71,a72,a73,a74,a75,a76,a77,a78,a79,a80,a81,a82,a83,a84,a85,a86,a87,a88,a89,a90,a91,a92,a93,a94,a95,a96,a97,a98,a99,a100,a101,a102,a103,a104,a105,a106,a107,a108,a109,a110,a111,a112,a113,a114,a115,a116,a117,a118,a119,a120,a121,a122,a123,a124,a125,a126,a127,a128,a129,a130,a131,a132,a133,a134,a135,a136,a137,a138,a139,a140,a141,a142,a143,a144,a145,a146,a147,a148,a149,a150,a151,a152,a153,a154,a155,a156,a157,a158,a159,a160,a161,a162,a163,a164,a165,a166,a167,a168,a169,a170,a171,a172,a173,a174,a175,a176,a177,a178,a179,a180,a181]

theorem full : directions 3 = blocks.flatten := by decide +kernel

def pass (xs : List Axis) : Bool := xs.all noFirst

theorem step {x : List Axis} {xs : List (List Axis)}
    (h : x.all noFirst = true) (k : xs.all pass = true) :
    (x :: xs).all pass = true := by rw [List.all_cons, k, show pass x = true from h]; rfl

theorem checked : blocks.all pass = true := by
  unfold blocks
  refine step ok0 ?_
  refine step ok1 ?_
  refine step ok2 ?_
  refine step ok3 ?_
  refine step ok4 ?_
  refine step ok5 ?_
  refine step ok6 ?_
  refine step ok7 ?_
  refine step ok8 ?_
  refine step ok9 ?_
  refine step ok10 ?_
  refine step ok11 ?_
  refine step ok12 ?_
  refine step ok13 ?_
  refine step ok14 ?_
  refine step ok15 ?_
  refine step ok16 ?_
  refine step ok17 ?_
  refine step ok18 ?_
  refine step ok19 ?_
  refine step ok20 ?_
  refine step ok21 ?_
  refine step ok22 ?_
  refine step ok23 ?_
  refine step ok24 ?_
  refine step ok25 ?_
  refine step ok26 ?_
  refine step ok27 ?_
  refine step ok28 ?_
  refine step ok29 ?_
  refine step ok30 ?_
  refine step ok31 ?_
  refine step ok32 ?_
  refine step ok33 ?_
  refine step ok34 ?_
  refine step ok35 ?_
  refine step ok36 ?_
  refine step ok37 ?_
  refine step ok38 ?_
  refine step ok39 ?_
  refine step ok40 ?_
  refine step ok41 ?_
  refine step ok42 ?_
  refine step ok43 ?_
  refine step ok44 ?_
  refine step ok45 ?_
  refine step ok46 ?_
  refine step ok47 ?_
  refine step ok48 ?_
  refine step ok49 ?_
  refine step ok50 ?_
  refine step ok51 ?_
  refine step ok52 ?_
  refine step ok53 ?_
  refine step ok54 ?_
  refine step ok55 ?_
  refine step ok56 ?_
  refine step ok57 ?_
  refine step ok58 ?_
  refine step ok59 ?_
  refine step ok60 ?_
  refine step ok61 ?_
  refine step ok62 ?_
  refine step ok63 ?_
  refine step ok64 ?_
  refine step ok65 ?_
  refine step ok66 ?_
  refine step ok67 ?_
  refine step ok68 ?_
  refine step ok69 ?_
  refine step ok70 ?_
  refine step ok71 ?_
  refine step ok72 ?_
  refine step ok73 ?_
  refine step ok74 ?_
  refine step ok75 ?_
  refine step ok76 ?_
  refine step ok77 ?_
  refine step ok78 ?_
  refine step ok79 ?_
  refine step ok80 ?_
  refine step ok81 ?_
  refine step ok82 ?_
  refine step ok83 ?_
  refine step ok84 ?_
  refine step ok85 ?_
  refine step ok86 ?_
  refine step ok87 ?_
  refine step ok88 ?_
  refine step ok89 ?_
  refine step ok90 ?_
  refine step ok91 ?_
  refine step ok92 ?_
  refine step ok93 ?_
  refine step ok94 ?_
  refine step ok95 ?_
  refine step ok96 ?_
  refine step ok97 ?_
  refine step ok98 ?_
  refine step ok99 ?_
  refine step ok100 ?_
  refine step ok101 ?_
  refine step ok102 ?_
  refine step ok103 ?_
  refine step ok104 ?_
  refine step ok105 ?_
  refine step ok106 ?_
  refine step ok107 ?_
  refine step ok108 ?_
  refine step ok109 ?_
  refine step ok110 ?_
  refine step ok111 ?_
  refine step ok112 ?_
  refine step ok113 ?_
  refine step ok114 ?_
  refine step ok115 ?_
  refine step ok116 ?_
  refine step ok117 ?_
  refine step ok118 ?_
  refine step ok119 ?_
  refine step ok120 ?_
  refine step ok121 ?_
  refine step ok122 ?_
  refine step ok123 ?_
  refine step ok124 ?_
  refine step ok125 ?_
  refine step ok126 ?_
  refine step ok127 ?_
  refine step ok128 ?_
  refine step ok129 ?_
  refine step ok130 ?_
  refine step ok131 ?_
  refine step ok132 ?_
  refine step ok133 ?_
  refine step ok134 ?_
  refine step ok135 ?_
  refine step ok136 ?_
  refine step ok137 ?_
  refine step ok138 ?_
  refine step ok139 ?_
  refine step ok140 ?_
  refine step ok141 ?_
  refine step ok142 ?_
  refine step ok143 ?_
  refine step ok144 ?_
  refine step ok145 ?_
  refine step ok146 ?_
  refine step ok147 ?_
  refine step ok148 ?_
  refine step ok149 ?_
  refine step ok150 ?_
  refine step ok151 ?_
  refine step ok152 ?_
  refine step ok153 ?_
  refine step ok154 ?_
  refine step ok155 ?_
  refine step ok156 ?_
  refine step ok157 ?_
  refine step ok158 ?_
  refine step ok159 ?_
  refine step ok160 ?_
  refine step ok161 ?_
  refine step ok162 ?_
  refine step ok163 ?_
  refine step ok164 ?_
  refine step ok165 ?_
  refine step ok166 ?_
  refine step ok167 ?_
  refine step ok168 ?_
  refine step ok169 ?_
  refine step ok170 ?_
  refine step ok171 ?_
  refine step ok172 ?_
  refine step ok173 ?_
  refine step ok174 ?_
  refine step ok175 ?_
  refine step ok176 ?_
  refine step ok177 ?_
  refine step ok178 ?_
  refine step ok179 ?_
  refine step ok180 ?_
  refine step ok181 ?_
  rfl

theorem noTriple (d : Axis) (s : Nat) (e : Axis) (t : Nat)
    (hd : d.valid 3) (hs : s < 3) (he : e.valid 2) (ht : t < 3) :
    tests (branch 2 e t (branch 3 d s (input 3))) = false := by
  have k : d ∈ directions 3 := (directions_spec d 3).2 hd
  rw [full, List.mem_flatten] at k
  obtain ⟨ys, hy, hd'⟩ := k
  have u := List.all_eq_true.mp checked ys hy
  have v := List.all_eq_true.mp (show ys.all noFirst = true from u) d hd'
  simp only [noFirst, noLast, List.all_eq_true, directions_spec, List.mem_range,
    Bool.not_eq_true'] at v
  exact v s hs e he t ht

#print axioms noTriple
end StrangeThree
