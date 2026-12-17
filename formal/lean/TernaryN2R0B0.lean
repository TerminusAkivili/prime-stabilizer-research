import TernaryN2R1B0

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
def v2_0_0_g : List Sym := [
⟨[56, 137],[],[0, 0, 0, 0],[2, 6, 18, 54]⟩,
⟨[56, 109],[],[0, 0, 0, 0],[2, 6, 9, 27]⟩,
⟨[21, 109],[],[0, 0, 0, 0],[6, 1, 9, 27]⟩,
⟨[34, 109],[],[0, 0, 0, 0],[1, 5, 9, 27]⟩,
⟨[31, 109],[],[0, 0, 0, 0],[1, 4, 9, 27]⟩,
⟨[109, 28],[],[0, 0, 0, 0],[9, 27, 1, 3]⟩,
⟨[28, 102],[],[0, 0, 0, 0],[1, 3, 54, 9]⟩,
⟨[28, 112],[],[0, 0, 0, 0],[1, 3, 9, 36]⟩]
def v2_0_0_e : List Edge := [
⟨1,[28, 109],[1],v2_1_0⟩,
⟨10,[28, 109],[1],v2_1_1⟩]
def v2_0_0_c : Cover := (.fork (.fork (.fork (.fork .hit .hit (.cut 0)) (.fork (.cut 2) (.cut 3) (.cut 4)) (.cut 0)) (.fork (.fork (.cut 5) .hit (.cut 1)) (.fork (.cut 2) (.cut 3) (.cut 4)) (.cut 1)) (.cut 0)) (.fork (.cut 6) (.fork (.fork (.cut 5) (.cut 5) (.cut 1)) (.fork (.cut 2) (.cut 3) (.cut 4)) (.cut 1)) (.cut 7)) (.cut 0))
theorem v2_0_0_ok : Verified 2 0 v2_0_0 :=
  .next (l:=4) (gs:=v2_0_0_g) (es:=v2_0_0_e) (c:=v2_0_0_c) rfl (by decide)
    (by decide +kernel) (cons v2_1_0_ok (cons v2_1_1_ok empty))

end Ternary.Data
