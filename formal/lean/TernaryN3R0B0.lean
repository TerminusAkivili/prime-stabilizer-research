import TernaryN3R1B0

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
def v3_0_0_g : List Sym := [
⟨[56, 109, 190],[],[0, 0, 0, 0, 0, 0],[2, 6, 9, 27, 81, 243]⟩,
⟨[109, 28, 190],[],[0, 0, 0, 0, 0, 0],[9, 27, 1, 3, 81, 243]⟩,
⟨[56, 137, 218],[],[0, 0, 0, 0, 0, 0],[2, 6, 18, 54, 162, 486]⟩,
⟨[21, 109, 190],[],[0, 0, 0, 0, 0, 0],[6, 1, 9, 27, 81, 243]⟩,
⟨[34, 109, 190],[],[0, 0, 0, 0, 0, 0],[1, 5, 9, 27, 81, 243]⟩,
⟨[31, 109, 190],[],[0, 0, 0, 0, 0, 0],[1, 4, 9, 27, 81, 243]⟩,
⟨[28, 137, 190],[],[0, 0, 0, 0, 0, 0],[1, 3, 18, 54, 81, 243]⟩,
⟨[28, 102, 190],[],[0, 0, 0, 0, 0, 0],[1, 3, 54, 9, 81, 243]⟩,
⟨[28, 112, 190],[],[0, 0, 0, 0, 0, 0],[1, 3, 9, 36, 81, 243]⟩,
⟨[28, 190, 109],[],[0, 0, 0, 0, 0, 0],[1, 3, 81, 243, 9, 27]⟩,
⟨[28, 109, 183],[],[0, 0, 0, 0, 0, 0],[1, 3, 9, 27, 486, 81]⟩,
⟨[28, 109, 193],[],[0, 0, 0, 0, 0, 0],[1, 3, 9, 27, 81, 324]⟩]
def v3_0_0_e : List Edge := [
⟨1,[28, 109, 190],[1],v3_1_0⟩,
⟨10,[28, 109, 190],[1],v3_1_1⟩,
⟨91,[28, 109, 190],[1],v3_1_2⟩]
def v3_0_0_c : Cover := (.fork (.fork (.fork (.fork (.fork (.fork .hit .hit (.cut 2)) (.fork (.cut 3) (.cut 4) (.cut 5)) (.cut 2)) (.fork (.fork (.cut 1) .hit (.cut 0)) (.fork (.cut 3) (.cut 4) (.cut 5)) (.cut 0)) (.cut 2)) (.fork (.cut 7) (.fork (.fork (.cut 1) (.cut 1) (.cut 0)) (.fork (.cut 3) (.cut 4) (.cut 5)) (.cut 0)) (.cut 8)) (.cut 2)) (.fork (.fork (.cut 9) (.fork (.fork (.cut 1) .hit (.cut 0)) (.fork (.cut 3) (.cut 4) (.cut 5)) (.cut 0)) (.cut 6)) (.fork (.cut 7) (.fork (.fork (.cut 1) (.cut 1) (.cut 0)) (.fork (.cut 3) (.cut 4) (.cut 5)) (.cut 0)) (.cut 8)) (.cut 6)) (.cut 2)) (.fork (.cut 10) (.fork (.fork (.cut 9) (.cut 9) (.cut 6)) (.fork (.cut 7) (.fork (.fork (.cut 1) (.cut 1) (.cut 0)) (.fork (.cut 3) (.cut 4) (.cut 5)) (.cut 0)) (.cut 8)) (.cut 6)) (.cut 11)) (.cut 2))
theorem v3_0_0_ok : Verified 3 0 v3_0_0 :=
  .next (l:=6) (gs:=v3_0_0_g) (es:=v3_0_0_e) (c:=v3_0_0_c) rfl (by decide)
    (by decide +kernel) (cons v3_1_0_ok (cons v3_1_1_ok (cons v3_1_2_ok empty)))

end Ternary.Data
