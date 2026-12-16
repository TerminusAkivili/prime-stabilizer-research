/- Plans for all 119 first-word types. Each plan specifies chart
indices, permutations and hyperplanes. Regenerate with emitFirst.py. -/
import SevenPaths
namespace SevenFirstAudit
open SevenAchieve SevenFirst SevenGame SevenPaths
set_option maxHeartbeats 0
set_option maxRecDepth 240000

def c0 : ProofData := ⟨(.split 5 17 51 (.split 5 51 255 (.split 5 255 65535 (.terminal 5) .skip) .skip) .skip),(.split 7 17 51 (.split 7 51 255 (.split 7 255 65535 (.terminal 7) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r0 : Alignment := ⟨(.fork 1754641 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754641 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok0 : checkAll (0, 0, 1) c0 = true ∧ follows (0, 0, 1) c0 r0 = true := by decide +kernel
def c1 : ProofData := ⟨(.split 1 17 51 (.split 1 51 255 (.split 1 255 65535 (.terminal 1) .skip) .skip) (.split 10 85 255 (.split 10 255 65535 (.terminal 10) .skip) .skip)),.skip,1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r1 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok1 : checkAll (0, 0, 2) c1 = true ∧ follows (0, 0, 2) c1 r1 = true := by decide +kernel
def c2 : ProofData := ⟨(.split 14 65 85 (.split 14 85 255 (.split 14 255 65535 (.terminal 14) .skip) .skip) .skip),(.split 20 65 85 (.split 20 85 255 (.split 20 255 65535 (.terminal 20) .skip) .skip) .skip),14,[(.terminal 14),.skip,(.terminal 20),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r2 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok2 : checkAll (0, 0, 3) c2 = true ∧ follows (0, 0, 3) c2 r2 = true := by decide +kernel
def c3 : ProofData := ⟨.skip,(.split 1 257 771 (.split 1 771 3855 (.split 1 3855 65535 (.terminal 1) .skip) .skip) (.split 10 1285 3855 (.split 10 3855 65535 (.terminal 10) .skip) .skip)),1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r3 : Alignment := ⟨.skip,(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok3 : checkAll (0, 0, 4) c3 = true ∧ follows (0, 0, 4) c3 r3 = true := by decide +kernel
def c4 : ProofData := ⟨(.split 20 1025 1285 (.split 20 1285 3855 (.split 20 3855 65535 (.terminal 20) .skip) .skip) .skip),(.split 14 1025 1285 (.split 14 1285 3855 (.split 14 3855 65535 (.terminal 14) .skip) .skip) .skip),14,[(.terminal 14),.skip,(.terminal 20),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r4 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok4 : checkAll (0, 0, 5) c4 = true ∧ follows (0, 0, 5) c4 r4 = true := by decide +kernel
def c5 : ProofData := ⟨.skip,(.split 0 257 771 (.split 0 771 3855 (.split 0 3855 65535 (.terminal 0) .skip) .skip) (.split 4 4369 13107 (.split 4 13107 65535 (.terminal 4) .skip) .skip)),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r5 : Alignment := ⟨.skip,(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok5 : checkAll (0, 0, 6) c5 = true ∧ follows (0, 0, 6) c5 r5 = true := by decide +kernel
def c6 : ProofData := ⟨(.split 22 16385 17025 (.split 22 17025 23205 (.split 22 23205 65535 (.terminal 22) .skip) .skip) (.split 29 20485 21845 (.split 29 21845 65535 (.terminal 29) .skip) .skip)),(.split 16 16385 17025 (.split 16 17025 23205 (.split 16 23205 65535 (.terminal 16) .skip) .skip) (.split 26 18465 23205 (.split 26 23205 65535 (.terminal 26) .skip) .skip)),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r6 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1174033 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1139033 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok6 : checkAll (0, 0, 7) c6 = true ∧ follows (0, 0, 7) c6 r6 = true := by decide +kernel
def c7 : ProofData := ⟨(.split 6 17 51 (.split 6 51 255 (.split 6 255 65535 (.terminal 6) .skip) .skip) .skip),(.split 8 17 51 (.split 8 51 255 (.split 8 255 65535 (.terminal 8) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r7 : Alignment := ⟨(.fork 1754641 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754641 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok7 : checkAll (0, 1, 0) c7 = true ∧ follows (0, 1, 0) c7 r7 = true := by decide +kernel
def c8 : ProofData := ⟨.skip,.skip,0,[]⟩
def r8 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok8 : checkAll (0, 1, 1) c8 = true ∧ follows (0, 1, 1) c8 r8 = true := by decide +kernel
def c9 : ProofData := ⟨(.split 17 65 85 (.split 17 85 255 (.split 17 255 65535 (.terminal 17) .skip) .skip) .skip),(.split 23 65 85 (.split 23 85 255 (.split 23 255 65535 (.terminal 23) .skip) .skip) .skip),17,[(.terminal 17),.skip,(.terminal 23),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r9 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok9 : checkAll (0, 1, 2) c9 = true ∧ follows (0, 1, 2) c9 r9 = true := by decide +kernel
def c10 : ProofData := ⟨.skip,.skip,0,[]⟩
def r10 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok10 : checkAll (0, 1, 3) c10 = true ∧ follows (0, 1, 3) c10 r10 = true := by decide +kernel
def c11 : ProofData := ⟨(.split 23 1025 1285 (.split 23 1285 3855 (.split 23 3855 65535 (.terminal 23) .skip) .skip) .skip),(.split 17 1025 1285 (.split 17 1285 3855 (.split 17 3855 65535 (.terminal 17) .skip) .skip) .skip),17,[(.terminal 17),.skip,(.terminal 23),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r11 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok11 : checkAll (0, 1, 4) c11 = true ∧ follows (0, 1, 4) c11 r11 = true := by decide +kernel
def c12 : ProofData := ⟨.skip,.skip,0,[]⟩
def r12 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok12 : checkAll (0, 1, 5) c12 = true ∧ follows (0, 1, 5) c12 r12 = true := by decide +kernel
def c13 : ProofData := ⟨(.split 8 4097 4369 (.split 8 4369 13107 (.split 8 13107 65535 (.terminal 8) .skip) .skip) .skip),(.split 6 4097 4369 (.split 6 4369 13107 (.split 6 13107 65535 (.terminal 6) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r13 : Alignment := ⟨(.fork 1754641 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754641 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok13 : checkAll (0, 1, 6) c13 = true ∧ follows (0, 1, 6) c13 r13 = true := by decide +kernel
def c14 : ProofData := ⟨(.split 2 17 51 (.split 2 51 255 (.split 2 255 65535 (.terminal 2) .skip) .skip) (.split 11 85 255 (.split 11 255 65535 (.terminal 11) .skip) .skip)),.skip,2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r14 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok14 : checkAll (0, 2, 0) c14 = true ∧ follows (0, 2, 0) c14 r14 = true := by decide +kernel
def c15 : ProofData := ⟨(.split 15 65 85 (.split 15 85 255 (.split 15 255 65535 (.terminal 15) .skip) .skip) .skip),(.split 21 65 85 (.split 21 85 255 (.split 21 255 65535 (.terminal 21) .skip) .skip) .skip),15,[(.terminal 15),.skip,(.terminal 21),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r15 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok15 : checkAll (0, 2, 1) c15 = true ∧ follows (0, 2, 1) c15 r15 = true := by decide +kernel
def c16 : ProofData := ⟨(.split 3 257 771 (.split 3 771 3855 (.split 3 3855 65535 (.terminal 3) .skip) .skip) (.split 12 1285 3855 (.split 12 3855 65535 (.terminal 12) .skip) .skip)),.skip,3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r16 : Alignment := ⟨(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok16 : checkAll (0, 2, 2) c16 = true ∧ follows (0, 2, 2) c16 r16 = true := by decide +kernel
def c17 : ProofData := ⟨(.split 16 1025 1285 (.split 16 1285 3855 (.split 16 3855 65535 (.terminal 16) .skip) .skip) .skip),(.split 22 1025 1285 (.split 22 1285 3855 (.split 22 3855 65535 (.terminal 22) .skip) .skip) .skip),16,[(.terminal 16),.skip,(.terminal 22),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r17 : Alignment := ⟨(.fork 1151402 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1151402 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok17 : checkAll (0, 2, 3) c17 = true ∧ follows (0, 2, 3) c17 r17 = true := by decide +kernel
def c18 : ProofData := ⟨(.split 0 1025 1285 (.split 0 1285 3855 (.split 0 3855 65535 (.terminal 0) .skip) (.split 4 13107 65535 (.terminal 4) .skip)) .skip),.skip,0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r18 : Alignment := ⟨(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok18 : checkAll (0, 2, 4) c18 = true ∧ follows (0, 2, 4) c18 r18 = true := by decide +kernel
def c19 : ProofData := ⟨(.split 5 8193 8481 (.split 5 8481 13107 (.split 5 13107 65535 (.terminal 5) .skip) .skip) .skip),(.split 7 8193 8481 (.split 7 8481 13107 (.split 7 13107 65535 (.terminal 7) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r19 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok19 : checkAll (0, 2, 5) c19 = true ∧ follows (0, 2, 5) c19 r19 = true := by decide +kernel
def c20 : ProofData := ⟨(.split 18 65 85 (.split 18 85 255 (.split 18 255 65535 (.terminal 18) .skip) .skip) .skip),(.split 24 65 85 (.split 24 85 255 (.split 24 255 65535 (.terminal 24) .skip) .skip) .skip),18,[(.terminal 18),.skip,(.terminal 24),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r20 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok20 : checkAll (0, 3, 0) c20 = true ∧ follows (0, 3, 0) c20 r20 = true := by decide +kernel
def c21 : ProofData := ⟨.skip,.skip,0,[]⟩
def r21 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok21 : checkAll (0, 3, 1) c21 = true ∧ follows (0, 3, 1) c21 r21 = true := by decide +kernel
def c22 : ProofData := ⟨(.split 19 1025 1285 (.split 19 1285 3855 (.split 19 3855 65535 (.terminal 19) .skip) .skip) .skip),(.split 25 1025 1285 (.split 25 1285 3855 (.split 25 3855 65535 (.terminal 25) .skip) .skip) .skip),19,[(.terminal 19),.skip,(.terminal 25),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r22 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok22 : checkAll (0, 3, 2) c22 = true ∧ follows (0, 3, 2) c22 r22 = true := by decide +kernel
def c23 : ProofData := ⟨.skip,.skip,0,[]⟩
def r23 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok23 : checkAll (0, 3, 3) c23 = true ∧ follows (0, 3, 3) c23 r23 = true := by decide +kernel
def c24 : ProofData := ⟨(.split 6 8193 8481 (.split 6 8481 13107 (.split 6 13107 65535 (.terminal 6) .skip) .skip) .skip),(.split 8 8193 8481 (.split 8 8481 13107 (.split 8 13107 65535 (.terminal 8) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r24 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok24 : checkAll (0, 3, 4) c24 = true ∧ follows (0, 3, 4) c24 r24 = true := by decide +kernel
def c25 : ProofData := ⟨.skip,(.split 2 1025 1285 (.split 2 1285 3855 (.split 2 3855 65535 (.terminal 2) .skip) (.split 11 3855 65535 (.terminal 11) .skip)) .skip),2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r25 : Alignment := ⟨.skip,(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok25 : checkAll (0, 4, 0) c25 = true ∧ follows (0, 4, 0) c25 r25 = true := by decide +kernel
def c26 : ProofData := ⟨(.split 21 2049 2313 (.split 21 2313 3855 (.split 21 3855 65535 (.terminal 21) .skip) .skip) .skip),(.split 15 2049 2313 (.split 15 2313 3855 (.split 15 3855 65535 (.terminal 15) .skip) .skip) .skip),15,[(.terminal 15),.skip,(.terminal 21),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r26 : Alignment := ⟨(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok26 : checkAll (0, 4, 1) c26 = true ∧ follows (0, 4, 1) c26 r26 = true := by decide +kernel
def c27 : ProofData := ⟨(.split 0 4097 4369 (.split 0 4369 13107 (.split 0 13107 65535 (.terminal 0) .skip) (.split 4 21845 65535 (.terminal 4) .skip)) .skip),.skip,0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r27 : Alignment := ⟨(.fork 856422 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok27 : checkAll (0, 4, 2) c27 = true ∧ follows (0, 4, 2) c27 r27 = true := by decide +kernel
def c28 : ProofData := ⟨(.split 5 16385 16705 (.split 5 16705 21845 (.split 5 21845 65535 (.terminal 5) .skip) .skip) .skip),(.split 7 16385 16705 (.split 7 16705 21845 (.split 7 21845 65535 (.terminal 7) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r28 : Alignment := ⟨(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok28 : checkAll (0, 4, 3) c28 = true ∧ follows (0, 4, 3) c28 r28 = true := by decide +kernel
def c29 : ProofData := ⟨(.split 24 2049 2313 (.split 24 2313 3855 (.split 24 3855 65535 (.terminal 24) .skip) .skip) .skip),(.split 18 2049 2313 (.split 18 2313 3855 (.split 18 3855 65535 (.terminal 18) .skip) .skip) .skip),18,[(.terminal 18),.skip,(.terminal 24),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r29 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok29 : checkAll (0, 5, 0) c29 = true ∧ follows (0, 5, 0) c29 r29 = true := by decide +kernel
def c30 : ProofData := ⟨.skip,.skip,0,[]⟩
def r30 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok30 : checkAll (0, 5, 1) c30 = true ∧ follows (0, 5, 1) c30 r30 = true := by decide +kernel
def c31 : ProofData := ⟨(.split 6 16385 16705 (.split 6 16705 21845 (.split 6 21845 65535 (.terminal 6) .skip) .skip) .skip),(.split 8 16385 16705 (.split 8 16705 21845 (.split 8 21845 65535 (.terminal 8) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r31 : Alignment := ⟨(.fork 1155637 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1155637 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok31 : checkAll (0, 5, 2) c31 = true ∧ follows (0, 5, 2) c31 r31 = true := by decide +kernel
def c32 : ProofData := ⟨.skip,(.split 0 16385 16705 (.split 0 16705 21845 (.split 0 21845 65535 (.terminal 0) (.terminal 4)) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r32 : Alignment := ⟨.skip,(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) (.leaf 219345)) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok32 : checkAll (0, 6, 0) c32 = true ∧ follows (0, 6, 0) c32 r32 = true := by decide +kernel
def c33 : ProofData := ⟨(.split 7 32769 33153 (.split 7 33153 39321 (.split 7 39321 65535 (.terminal 7) .skip) .skip) .skip),(.split 5 32769 33153 (.split 5 33153 39321 (.split 5 39321 65535 (.terminal 5) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r33 : Alignment := ⟨(.fork 1455496 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1455496 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok33 : checkAll (0, 6, 1) c33 = true ∧ follows (0, 6, 1) c33 r33 = true := by decide +kernel
def c34 : ProofData := ⟨(.split 25 32769 33345 (.split 25 33345 38505 (.split 25 38505 65535 (.terminal 25) .skip) .skip) (.split 28 40965 42405 (.split 28 42405 65535 (.terminal 28) .skip) .skip)),(.split 19 32769 33345 (.split 19 33345 38505 (.split 19 38505 65535 (.terminal 19) .skip) .skip) (.split 27 33825 38505 (.split 27 38505 65535 (.terminal 27) .skip) .skip)),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r34 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1655115 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok34 : checkAll (0, 7, 0) c34 = true ∧ follows (0, 7, 0) c34 r34 = true := by decide +kernel
def c35 : ProofData := ⟨(.split 0 3 15 (.split 0 15 255 (.split 0 255 65535 (.terminal 0) .skip) .skip) .skip),(.split 4 17 51 (.split 4 51 255 (.split 4 255 65535 (.terminal 4) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r35 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 219345 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok35 : checkAll (1, 0, 0) c35 = true ∧ follows (1, 0, 0) c35 r35 = true := by decide +kernel
def c36 : ProofData := ⟨.skip,.skip,0,[]⟩
def r36 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok36 : checkAll (1, 0, 1) c36 = true ∧ follows (1, 0, 1) c36 r36 = true := by decide +kernel
def c37 : ProofData := ⟨(.split 1 33 51 (.split 1 51 255 (.split 1 255 65535 (.terminal 1) .skip) .skip) .skip),(.split 10 65 85 (.split 10 85 255 (.split 10 255 65535 (.terminal 10) .skip) .skip) .skip),1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r37 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 219345 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok37 : checkAll (1, 0, 2) c37 = true ∧ follows (1, 0, 2) c37 r37 = true := by decide +kernel
def c38 : ProofData := ⟨.skip,.skip,0,[]⟩
def r38 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok38 : checkAll (1, 0, 3) c38 = true ∧ follows (1, 0, 3) c38 r38 = true := by decide +kernel
def c39 : ProofData := ⟨(.split 10 1025 1285 (.split 10 1285 3855 (.split 10 3855 65535 (.terminal 10) .skip) .skip) .skip),(.split 1 513 771 (.split 1 771 3855 (.split 1 3855 65535 (.terminal 1) .skip) .skip) .skip),1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r39 : Alignment := ⟨(.fork 144501 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok39 : checkAll (1, 0, 4) c39 = true ∧ follows (1, 0, 4) c39 r39 = true := by decide +kernel
def c40 : ProofData := ⟨.skip,.skip,0,[]⟩
def r40 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok40 : checkAll (1, 0, 5) c40 = true ∧ follows (1, 0, 5) c40 r40 = true := by decide +kernel
def c41 : ProofData := ⟨(.split 4 4097 4369 (.split 4 4369 13107 (.split 4 13107 65535 (.terminal 4) .skip) .skip) .skip),(.split 0 513 771 (.split 0 771 3855 (.split 0 3855 65535 (.terminal 0) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r41 : Alignment := ⟨(.fork 219345 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok41 : checkAll (1, 0, 6) c41 = true ∧ follows (1, 0, 6) c41 r41 = true := by decide +kernel
def c42 : ProofData := ⟨.skip,.skip,0,[]⟩
def r42 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok42 : checkAll (1, 1, 0) c42 = true ∧ follows (1, 1, 0) c42 r42 = true := by decide +kernel
def c43 : ProofData := ⟨.skip,.skip,0,[]⟩
def r43 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok43 : checkAll (1, 1, 1) c43 = true ∧ follows (1, 1, 1) c43 r43 = true := by decide +kernel
def c44 : ProofData := ⟨.skip,.skip,0,[]⟩
def r44 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok44 : checkAll (1, 1, 2) c44 = true ∧ follows (1, 1, 2) c44 r44 = true := by decide +kernel
def c45 : ProofData := ⟨.skip,.skip,0,[]⟩
def r45 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok45 : checkAll (1, 1, 3) c45 = true ∧ follows (1, 1, 3) c45 r45 = true := by decide +kernel
def c46 : ProofData := ⟨.skip,.skip,0,[]⟩
def r46 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok46 : checkAll (1, 1, 4) c46 = true ∧ follows (1, 1, 4) c46 r46 = true := by decide +kernel
def c47 : ProofData := ⟨.skip,.skip,0,[]⟩
def r47 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok47 : checkAll (1, 1, 5) c47 = true ∧ follows (1, 1, 5) c47 r47 = true := by decide +kernel
def c48 : ProofData := ⟨(.split 2 33 51 (.split 2 51 255 (.split 2 255 65535 (.terminal 2) .skip) .skip) .skip),(.split 11 65 85 (.split 11 85 255 (.split 11 255 65535 (.terminal 11) .skip) .skip) .skip),2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r48 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 219345 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok48 : checkAll (1, 2, 0) c48 = true ∧ follows (1, 2, 0) c48 r48 = true := by decide +kernel
def c49 : ProofData := ⟨.skip,.skip,0,[]⟩
def r49 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok49 : checkAll (1, 2, 1) c49 = true ∧ follows (1, 2, 1) c49 r49 = true := by decide +kernel
def c50 : ProofData := ⟨(.split 3 513 1545 (.split 3 1545 3855 (.split 3 3855 65535 (.terminal 3) .skip) .skip) (.split 13 153 255 (.split 13 255 65535 (.terminal 13) .skip) .skip)),(.split 9 4097 36873 (.split 9 36873 38505 (.split 9 38505 65535 (.terminal 9) .skip) .skip) (.split 12 1545 3855 (.split 12 3855 65535 (.terminal 12) .skip) .skip)),3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r50 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 560483 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 1654989 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 928368 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok50 : checkAll (1, 2, 2) c50 = true ∧ follows (1, 2, 2) c50 r50 = true := by decide +kernel
def c51 : ProofData := ⟨.skip,.skip,0,[]⟩
def r51 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok51 : checkAll (1, 2, 3) c51 = true ∧ follows (1, 2, 3) c51 r51 = true := by decide +kernel
def c52 : ProofData := ⟨(.split 0 2049 2313 (.split 0 2313 3855 (.split 0 3855 65535 (.terminal 0) .skip) .skip) .skip),(.split 4 8193 8481 (.split 4 8481 13107 (.split 4 13107 65535 (.terminal 4) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r52 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 219345 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok52 : checkAll (1, 2, 4) c52 = true ∧ follows (1, 2, 4) c52 r52 = true := by decide +kernel
def c53 : ProofData := ⟨.skip,.skip,0,[]⟩
def r53 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok53 : checkAll (1, 3, 0) c53 = true ∧ follows (1, 3, 0) c53 r53 = true := by decide +kernel
def c54 : ProofData := ⟨.skip,.skip,0,[]⟩
def r54 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok54 : checkAll (1, 3, 1) c54 = true ∧ follows (1, 3, 1) c54 r54 = true := by decide +kernel
def c55 : ProofData := ⟨.skip,.skip,0,[]⟩
def r55 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok55 : checkAll (1, 3, 2) c55 = true ∧ follows (1, 3, 2) c55 r55 = true := by decide +kernel
def c56 : ProofData := ⟨.skip,.skip,0,[]⟩
def r56 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok56 : checkAll (1, 3, 3) c56 = true ∧ follows (1, 3, 3) c56 r56 = true := by decide +kernel
def c57 : ProofData := ⟨(.split 11 2049 2313 (.split 11 2313 3855 (.split 11 3855 65535 (.terminal 11) .skip) .skip) .skip),(.split 2 2049 2313 (.split 2 2313 3855 (.split 2 3855 65535 (.terminal 2) .skip) .skip) .skip),2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r57 : Alignment := ⟨(.fork 144501 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok57 : checkAll (1, 4, 0) c57 = true ∧ follows (1, 4, 0) c57 r57 = true := by decide +kernel
def c58 : ProofData := ⟨.skip,.skip,0,[]⟩
def r58 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok58 : checkAll (1, 4, 1) c58 = true ∧ follows (1, 4, 1) c58 r58 = true := by decide +kernel
def c59 : ProofData := ⟨(.split 0 8193 8481 (.split 0 8481 13107 (.split 0 13107 65535 (.terminal 0) .skip) .skip) .skip),(.split 4 16385 16705 (.split 4 16705 21845 (.split 4 21845 65535 (.terminal 4) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r59 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 144501 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok59 : checkAll (1, 4, 2) c59 = true ∧ follows (1, 4, 2) c59 r59 = true := by decide +kernel
def c60 : ProofData := ⟨.skip,.skip,0,[]⟩
def r60 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok60 : checkAll (1, 5, 0) c60 = true ∧ follows (1, 5, 0) c60 r60 = true := by decide +kernel
def c61 : ProofData := ⟨.skip,.skip,0,[]⟩
def r61 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok61 : checkAll (1, 5, 1) c61 = true ∧ follows (1, 5, 1) c61 r61 = true := by decide +kernel
def c62 : ProofData := ⟨(.split 4 32769 33153 (.split 4 33153 39321 (.split 4 39321 65535 (.terminal 4) .skip) .skip) .skip),(.split 0 32769 33153 (.split 0 33153 39321 (.split 0 39321 65535 (.terminal 0) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r62 : Alignment := ⟨(.fork 219345 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok62 : checkAll (1, 6, 0) c62 = true ∧ follows (1, 6, 0) c62 r62 = true := by decide +kernel
def c63 : ProofData := ⟨(.split 0 5 15 (.split 0 15 255 (.split 0 255 65535 (.terminal 0) .skip) .skip) (.split 4 51 255 (.split 4 255 65535 (.terminal 4) .skip) .skip)),.skip,0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r63 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok63 : checkAll (2, 0, 0) c63 = true ∧ follows (2, 0, 0) c63 r63 = true := by decide +kernel
def c64 : ProofData := ⟨(.split 5 33 51 (.split 5 51 255 (.split 5 255 65535 (.terminal 5) .skip) .skip) .skip),(.split 7 33 51 (.split 7 51 255 (.split 7 255 65535 (.terminal 7) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r64 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok64 : checkAll (2, 0, 1) c64 = true ∧ follows (2, 0, 1) c64 r64 = true := by decide +kernel
def c65 : ProofData := ⟨(.split 3 17 51 (.split 3 51 255 (.split 3 255 65535 (.terminal 3) .skip) .skip) (.split 12 85 255 (.split 12 255 65535 (.terminal 12) .skip) .skip)),.skip,3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r65 : Alignment := ⟨(.fork 1741012 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok65 : checkAll (2, 0, 2) c65 = true ∧ follows (2, 0, 2) c65 r65 = true := by decide +kernel
def c66 : ProofData := ⟨(.split 16 65 85 (.split 16 85 255 (.split 16 255 65535 (.terminal 16) .skip) .skip) .skip),(.split 22 65 85 (.split 22 85 255 (.split 22 255 65535 (.terminal 22) .skip) .skip) .skip),16,[(.terminal 16),.skip,(.terminal 22),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r66 : Alignment := ⟨(.fork 1741082 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1741082 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok66 : checkAll (2, 0, 3) c66 = true ∧ follows (2, 0, 3) c66 r66 = true := by decide +kernel
def c67 : ProofData := ⟨(.split 2 257 771 (.split 2 771 3855 (.split 2 3855 65535 (.terminal 2) .skip) .skip) (.split 11 1285 3855 (.split 11 3855 65535 (.terminal 11) .skip) .skip)),.skip,2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r67 : Alignment := ⟨(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok67 : checkAll (2, 0, 4) c67 = true ∧ follows (2, 0, 4) c67 r67 = true := by decide +kernel
def c68 : ProofData := ⟨(.split 15 1025 1285 (.split 15 1285 3855 (.split 15 3855 65535 (.terminal 15) .skip) .skip) .skip),(.split 21 1025 1285 (.split 21 1285 3855 (.split 21 3855 65535 (.terminal 21) .skip) .skip) .skip),15,[(.terminal 15),.skip,(.terminal 21),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r68 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok68 : checkAll (2, 0, 5) c68 = true ∧ follows (2, 0, 5) c68 r68 = true := by decide +kernel
def c69 : ProofData := ⟨(.split 6 33 51 (.split 6 51 255 (.split 6 255 65535 (.terminal 6) .skip) .skip) .skip),(.split 8 33 51 (.split 8 51 255 (.split 8 255 65535 (.terminal 8) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r69 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok69 : checkAll (2, 1, 0) c69 = true ∧ follows (2, 1, 0) c69 r69 = true := by decide +kernel
def c70 : ProofData := ⟨.skip,.skip,0,[]⟩
def r70 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok70 : checkAll (2, 1, 1) c70 = true ∧ follows (2, 1, 1) c70 r70 = true := by decide +kernel
def c71 : ProofData := ⟨(.split 19 65 33345 (.split 19 33345 38505 (.split 19 38505 65535 (.terminal 19) .skip) .skip) (.split 28 40965 42405 (.split 28 42405 65535 (.terminal 28) .skip) .skip)),(.split 25 65 33345 (.split 25 33345 38505 (.split 25 38505 65535 (.terminal 25) .skip) .skip) (.split 27 33825 38505 (.split 27 38505 65535 (.terminal 27) .skip) .skip)),19,[(.terminal 19),.skip,(.terminal 25),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r71 : Alignment := ⟨(.fork 1741082 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 1741082 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1655115 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok71 : checkAll (2, 1, 2) c71 = true ∧ follows (2, 1, 2) c71 r71 = true := by decide +kernel
def c72 : ProofData := ⟨.skip,.skip,0,[]⟩
def r72 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok72 : checkAll (2, 1, 3) c72 = true ∧ follows (2, 1, 3) c72 r72 = true := by decide +kernel
def c73 : ProofData := ⟨(.split 18 1025 1285 (.split 18 1285 3855 (.split 18 3855 65535 (.terminal 18) .skip) .skip) .skip),(.split 24 1025 1285 (.split 24 1285 3855 (.split 24 3855 65535 (.terminal 24) .skip) .skip) .skip),18,[(.terminal 18),.skip,(.terminal 24),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r73 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok73 : checkAll (2, 1, 4) c73 = true ∧ follows (2, 1, 4) c73 r73 = true := by decide +kernel
def c74 : ProofData := ⟨(.split 3 65 85 (.split 3 85 255 (.split 3 255 65535 (.terminal 3) .skip) (.split 12 255 65535 (.terminal 12) .skip)) .skip),.skip,3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r74 : Alignment := ⟨(.fork 289492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok74 : checkAll (2, 2, 0) c74 = true ∧ follows (2, 2, 0) c74 r74 = true := by decide +kernel
def c75 : ProofData := ⟨(.split 16 129 17025 (.split 16 17025 23205 (.split 16 23205 65535 (.terminal 16) .skip) .skip) (.split 29 20485 21845 (.split 29 21845 65535 (.terminal 29) .skip) .skip)),(.split 22 129 17025 (.split 22 17025 23205 (.split 22 23205 65535 (.terminal 22) .skip) .skip) (.split 26 18465 23205 (.split 26 23205 65535 (.terminal 26) .skip) .skip)),16,[(.terminal 16),.skip,(.terminal 22),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r75 : Alignment := ⟨(.fork 289492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1174033 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 289492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1139033 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok75 : checkAll (2, 2, 1) c75 = true ∧ follows (2, 2, 1) c75 r75 = true := by decide +kernel
def c76 : ProofData := ⟨(.split 9 32769 33153 (.split 9 33153 39321 (.split 9 39321 65535 (.terminal 9) .skip) .skip) (.split 13 33153 39321 (.split 13 39321 65535 (.terminal 13) .skip) .skip)),(.split 3 1025 1285 (.split 3 1285 3855 (.split 3 3855 65535 (.terminal 3) .skip) (.split 12 3855 65535 (.terminal 12) .skip)) .skip),3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r76 : Alignment := ⟨(.fork 441504 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 1587369 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 874566 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok76 : checkAll (2, 2, 2) c76 = true ∧ follows (2, 2, 2) c76 r76 = true := by decide +kernel
def c77 : ProofData := ⟨(.split 22 2049 2313 (.split 22 2313 3855 (.split 22 3855 65535 (.terminal 22) .skip) .skip) .skip),(.split 16 2049 2313 (.split 16 2313 3855 (.split 16 3855 65535 (.terminal 16) .skip) .skip) .skip),16,[(.terminal 16),.skip,(.terminal 22),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r77 : Alignment := ⟨(.fork 879172 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 879172 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok77 : checkAll (2, 2, 3) c77 = true ∧ follows (2, 2, 3) c77 r77 = true := by decide +kernel
def c78 : ProofData := ⟨(.split 19 129 153 (.split 19 153 255 (.split 19 255 65535 (.terminal 19) .skip) .skip) .skip),(.split 25 129 153 (.split 25 153 255 (.split 25 255 65535 (.terminal 25) .skip) .skip) .skip),19,[(.terminal 19),.skip,(.terminal 25),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r78 : Alignment := ⟨(.fork 289562 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 289562 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok78 : checkAll (2, 3, 0) c78 = true ∧ follows (2, 3, 0) c78 r78 = true := by decide +kernel
def c79 : ProofData := ⟨.skip,.skip,0,[]⟩
def r79 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok79 : checkAll (2, 3, 1) c79 = true ∧ follows (2, 3, 1) c79 r79 = true := by decide +kernel
def c80 : ProofData := ⟨(.split 25 2049 2313 (.split 25 2313 3855 (.split 25 3855 65535 (.terminal 25) .skip) .skip) .skip),(.split 19 2049 2313 (.split 19 2313 3855 (.split 19 3855 65535 (.terminal 19) .skip) .skip) .skip),19,[(.terminal 19),.skip,(.terminal 25),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r80 : Alignment := ⟨(.fork 1174082 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1174082 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok80 : checkAll (2, 3, 2) c80 = true ∧ follows (2, 3, 2) c80 r80 = true := by decide +kernel
def c81 : ProofData := ⟨(.split 1 1025 1285 (.split 1 1285 3855 (.split 1 3855 65535 (.terminal 1) .skip) (.split 10 3855 65535 (.terminal 10) .skip)) .skip),.skip,1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r81 : Alignment := ⟨(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok81 : checkAll (2, 4, 0) c81 = true ∧ follows (2, 4, 0) c81 r81 = true := by decide +kernel
def c82 : ProofData := ⟨(.split 14 2049 2313 (.split 14 2313 3855 (.split 14 3855 65535 (.terminal 14) .skip) .skip) .skip),(.split 20 2049 2313 (.split 20 2313 3855 (.split 20 3855 65535 (.terminal 20) .skip) .skip) .skip),14,[(.terminal 14),.skip,(.terminal 20),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r82 : Alignment := ⟨(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok82 : checkAll (2, 4, 1) c82 = true ∧ follows (2, 4, 1) c82 r82 = true := by decide +kernel
def c83 : ProofData := ⟨(.split 17 2049 2313 (.split 17 2313 3855 (.split 17 3855 65535 (.terminal 17) .skip) .skip) .skip),(.split 23 2049 2313 (.split 23 2313 3855 (.split 23 3855 65535 (.terminal 23) .skip) .skip) .skip),17,[(.terminal 17),.skip,(.terminal 23),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r83 : Alignment := ⟨(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1754690 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok83 : checkAll (2, 5, 0) c83 = true ∧ follows (2, 5, 0) c83 r83 = true := by decide +kernel
def c84 : ProofData := ⟨(.split 0 9 15 (.split 0 15 255 (.split 0 255 65535 (.terminal 0) .skip) .skip) .skip),(.split 4 33 51 (.split 4 51 255 (.split 4 255 65535 (.terminal 4) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r84 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 743624 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok84 : checkAll (3, 0, 0) c84 = true ∧ follows (3, 0, 0) c84 r84 = true := by decide +kernel
def c85 : ProofData := ⟨.skip,.skip,0,[]⟩
def r85 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok85 : checkAll (3, 0, 1) c85 = true ∧ follows (3, 0, 1) c85 r85 = true := by decide +kernel
def c86 : ProofData := ⟨(.split 3 33 51 (.split 3 51 255 (.split 3 255 65535 (.terminal 3) .skip) .skip) .skip),(.split 12 65 85 (.split 12 85 255 (.split 12 255 65535 (.terminal 12) .skip) .skip) .skip),3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r86 : Alignment := ⟨(.fork 1745688 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 741923 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok86 : checkAll (3, 0, 2) c86 = true ∧ follows (3, 0, 2) c86 r86 = true := by decide +kernel
def c87 : ProofData := ⟨.skip,.skip,0,[]⟩
def r87 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok87 : checkAll (3, 0, 3) c87 = true ∧ follows (3, 0, 3) c87 r87 = true := by decide +kernel
def c88 : ProofData := ⟨(.split 2 513 771 (.split 2 771 3855 (.split 2 3855 65535 (.terminal 2) .skip) .skip) .skip),(.split 11 1025 1285 (.split 11 1285 3855 (.split 11 3855 65535 (.terminal 11) .skip) .skip) .skip),2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r88 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 743624 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok88 : checkAll (3, 0, 4) c88 = true ∧ follows (3, 0, 4) c88 r88 = true := by decide +kernel
def c89 : ProofData := ⟨.skip,.skip,0,[]⟩
def r89 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok89 : checkAll (3, 1, 0) c89 = true ∧ follows (3, 1, 0) c89 r89 = true := by decide +kernel
def c90 : ProofData := ⟨.skip,.skip,0,[]⟩
def r90 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok90 : checkAll (3, 1, 1) c90 = true ∧ follows (3, 1, 1) c90 r90 = true := by decide +kernel
def c91 : ProofData := ⟨.skip,.skip,0,[]⟩
def r91 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok91 : checkAll (3, 1, 2) c91 = true ∧ follows (3, 1, 2) c91 r91 = true := by decide +kernel
def c92 : ProofData := ⟨.skip,.skip,0,[]⟩
def r92 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok92 : checkAll (3, 1, 3) c92 = true ∧ follows (3, 1, 3) c92 r92 = true := by decide +kernel
def c93 : ProofData := ⟨(.split 3 129 153 (.split 3 153 255 (.split 3 255 65535 (.terminal 3) .skip) .skip) .skip),(.split 12 129 153 (.split 12 153 255 (.split 12 255 65535 (.terminal 12) .skip) .skip) .skip),3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r93 : Alignment := ⟨(.fork 584472 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 560483 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok93 : checkAll (3, 2, 0) c93 = true ∧ follows (3, 2, 0) c93 r93 = true := by decide +kernel
def c94 : ProofData := ⟨.skip,.skip,0,[]⟩
def r94 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok94 : checkAll (3, 2, 1) c94 = true ∧ follows (3, 2, 1) c94 r94 = true := by decide +kernel
def c95 : ProofData := ⟨(.split 12 2049 2313 (.split 12 2313 3855 (.split 12 3855 65535 (.terminal 12) .skip) .skip) .skip),(.split 3 2049 2313 (.split 3 2313 3855 (.split 3 3855 65535 (.terminal 3) .skip) .skip) .skip),3,[(.terminal 3),(.terminal 12),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r95 : Alignment := ⟨(.fork 671048 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1174152 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok95 : checkAll (3, 2, 2) c95 = true ∧ follows (3, 2, 2) c95 r95 = true := by decide +kernel
def c96 : ProofData := ⟨.skip,.skip,0,[]⟩
def r96 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok96 : checkAll (3, 3, 0) c96 = true ∧ follows (3, 3, 0) c96 r96 = true := by decide +kernel
def c97 : ProofData := ⟨.skip,.skip,0,[]⟩
def r97 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok97 : checkAll (3, 3, 1) c97 = true ∧ follows (3, 3, 1) c97 r97 = true := by decide +kernel
def c98 : ProofData := ⟨(.split 1 2049 2313 (.split 1 2313 3855 (.split 1 3855 65535 (.terminal 1) .skip) .skip) .skip),(.split 10 2049 2313 (.split 10 2313 3855 (.split 10 3855 65535 (.terminal 10) .skip) .skip) .skip),1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r98 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 743624 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok98 : checkAll (3, 4, 0) c98 = true ∧ follows (3, 4, 0) c98 r98 = true := by decide +kernel
def c99 : ProofData := ⟨.skip,(.split 0 17 51 (.split 0 51 255 (.split 0 255 65535 (.terminal 0) .skip) .skip) (.split 4 85 255 (.split 4 255 65535 (.terminal 4) .skip) .skip)),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r99 : Alignment := ⟨.skip,(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 219345 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok99 : checkAll (4, 0, 0) c99 = true ∧ follows (4, 0, 0) c99 r99 = true := by decide +kernel
def c100 : ProofData := ⟨(.split 7 65 85 (.split 7 85 255 (.split 7 255 65535 (.terminal 7) .skip) .skip) .skip),(.split 5 65 85 (.split 5 85 255 (.split 5 255 65535 (.terminal 5) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r100 : Alignment := ⟨(.fork 856373 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856373 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok100 : checkAll (4, 0, 1) c100 = true ∧ follows (4, 0, 1) c100 r100 = true := by decide +kernel
def c101 : ProofData := ⟨(.split 2 65 85 (.split 2 85 255 (.split 2 255 65535 (.terminal 2) .skip) (.split 11 255 65535 (.terminal 11) .skip)) .skip),.skip,2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r101 : Alignment := ⟨(.fork 856422 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok101 : checkAll (4, 0, 2) c101 = true ∧ follows (4, 0, 2) c101 r101 = true := by decide +kernel
def c102 : ProofData := ⟨(.split 15 129 153 (.split 15 153 255 (.split 15 255 65535 (.terminal 15) .skip) .skip) .skip),(.split 21 129 153 (.split 21 153 255 (.split 21 255 65535 (.terminal 21) .skip) .skip) .skip),15,[(.terminal 15),.skip,(.terminal 21),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r102 : Alignment := ⟨(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok102 : checkAll (4, 0, 3) c102 = true ∧ follows (4, 0, 3) c102 r102 = true := by decide +kernel
def c103 : ProofData := ⟨(.split 8 65 85 (.split 8 85 255 (.split 8 255 65535 (.terminal 8) .skip) .skip) .skip),(.split 6 65 85 (.split 6 85 255 (.split 6 255 65535 (.terminal 6) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r103 : Alignment := ⟨(.fork 856373 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856373 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok103 : checkAll (4, 1, 0) c103 = true ∧ follows (4, 1, 0) c103 r103 = true := by decide +kernel
def c104 : ProofData := ⟨.skip,.skip,0,[]⟩
def r104 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok104 : checkAll (4, 1, 1) c104 = true ∧ follows (4, 1, 1) c104 r104 = true := by decide +kernel
def c105 : ProofData := ⟨(.split 18 129 153 (.split 18 153 255 (.split 18 255 65535 (.terminal 18) .skip) .skip) .skip),(.split 24 129 153 (.split 24 153 255 (.split 24 255 65535 (.terminal 24) .skip) .skip) .skip),18,[(.terminal 18),.skip,(.terminal 24),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r105 : Alignment := ⟨(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok105 : checkAll (4, 1, 2) c105 = true ∧ follows (4, 1, 2) c105 r105 = true := by decide +kernel
def c106 : ProofData := ⟨(.split 1 65 85 (.split 1 85 255 (.split 1 255 65535 (.terminal 1) .skip) (.split 10 255 65535 (.terminal 10) .skip)) .skip),.skip,1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r106 : Alignment := ⟨(.fork 856422 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),.skip,[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok106 : checkAll (4, 2, 0) c106 = true ∧ follows (4, 2, 0) c106 r106 = true := by decide +kernel
def c107 : ProofData := ⟨(.split 14 129 153 (.split 14 153 255 (.split 14 255 65535 (.terminal 14) .skip) .skip) .skip),(.split 20 129 153 (.split 20 153 255 (.split 20 255 65535 (.terminal 20) .skip) .skip) .skip),14,[(.terminal 14),.skip,(.terminal 20),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r107 : Alignment := ⟨(.fork 856422 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856422 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok107 : checkAll (4, 2, 1) c107 = true ∧ follows (4, 2, 1) c107 r107 = true := by decide +kernel
def c108 : ProofData := ⟨(.split 17 129 153 (.split 17 153 255 (.split 17 255 65535 (.terminal 17) .skip) .skip) .skip),(.split 23 129 153 (.split 23 153 255 (.split 23 255 65535 (.terminal 23) .skip) .skip) .skip),17,[(.terminal 17),.skip,(.terminal 23),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r108 : Alignment := ⟨(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 856492 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok108 : checkAll (4, 3, 0) c108 = true ∧ follows (4, 3, 0) c108 r108 = true := by decide +kernel
def c109 : ProofData := ⟨(.split 4 65 85 (.split 4 85 255 (.split 4 255 65535 (.terminal 4) .skip) .skip) .skip),(.split 0 33 51 (.split 0 51 255 (.split 0 255 65535 (.terminal 0) .skip) .skip) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r109 : Alignment := ⟨(.fork 1155637 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok109 : checkAll (5, 0, 0) c109 = true ∧ follows (5, 0, 0) c109 r109 = true := by decide +kernel
def c110 : ProofData := ⟨.skip,.skip,0,[]⟩
def r110 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok110 : checkAll (5, 0, 1) c110 = true ∧ follows (5, 0, 1) c110 r110 = true := by decide +kernel
def c111 : ProofData := ⟨(.split 2 129 153 (.split 2 153 255 (.split 2 255 65535 (.terminal 2) .skip) .skip) .skip),(.split 11 129 153 (.split 11 153 255 (.split 11 255 65535 (.terminal 11) .skip) .skip) .skip),2,[(.terminal 2),(.terminal 11),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r111 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1155637 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok111 : checkAll (5, 0, 2) c111 = true ∧ follows (5, 0, 2) c111 r111 = true := by decide +kernel
def c112 : ProofData := ⟨.skip,.skip,0,[]⟩
def r112 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok112 : checkAll (5, 1, 0) c112 = true ∧ follows (5, 1, 0) c112 r112 = true := by decide +kernel
def c113 : ProofData := ⟨.skip,.skip,0,[]⟩
def r113 : Alignment := ⟨.skip,.skip,[]⟩
theorem ok113 : checkAll (5, 1, 1) c113 = true ∧ follows (5, 1, 1) c113 r113 = true := by decide +kernel
def c114 : ProofData := ⟨(.split 1 129 153 (.split 1 153 255 (.split 1 255 65535 (.terminal 1) .skip) .skip) .skip),(.split 10 129 153 (.split 10 153 255 (.split 10 255 65535 (.terminal 10) .skip) .skip) .skip),1,[(.terminal 1),(.terminal 10),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r114 : Alignment := ⟨(.fork 1156008 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1155637 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok114 : checkAll (5, 2, 0) c114 = true ∧ follows (5, 2, 0) c114 r114 = true := by decide +kernel
def c115 : ProofData := ⟨.skip,(.split 0 65 85 (.split 0 85 255 (.split 0 255 65535 (.terminal 0) .skip) (.split 4 255 65535 (.terminal 4) .skip)) .skip),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r115 : Alignment := ⟨.skip,(.fork 1455174 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) (.fork 219345 (.leaf 1754760) .skip)) .skip),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok115 : checkAll (6, 0, 0) c115 = true ∧ follows (6, 0, 0) c115 r115 = true := by decide +kernel
def c116 : ProofData := ⟨(.split 7 129 153 (.split 7 153 255 (.split 7 255 65535 (.terminal 7) .skip) .skip) .skip),(.split 5 129 153 (.split 5 153 255 (.split 5 255 65535 (.terminal 5) .skip) .skip) .skip),5,[(.terminal 5),.skip,.skip,.skip,(.terminal 7),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r116 : Alignment := ⟨(.fork 1455496 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1455496 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok116 : checkAll (6, 0, 1) c116 = true ∧ follows (6, 0, 1) c116 r116 = true := by decide +kernel
def c117 : ProofData := ⟨(.split 8 129 153 (.split 8 153 255 (.split 8 255 65535 (.terminal 8) .skip) .skip) .skip),(.split 6 129 153 (.split 6 153 255 (.split 6 255 65535 (.terminal 6) .skip) .skip) .skip),6,[(.terminal 6),.skip,.skip,.skip,(.terminal 8),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r117 : Alignment := ⟨(.fork 1455496 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),(.fork 1455496 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) .skip),[(.leaf 1754760),.skip,.skip,.skip,(.leaf 1754760),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok117 : checkAll (6, 1, 0) c117 = true ∧ follows (6, 1, 0) c117 r117 = true := by decide +kernel
def c118 : ProofData := ⟨(.split 12 9 1545 (.split 12 1545 3855 (.split 12 3855 65535 (.terminal 12) .skip) .skip) (.split 13 153 255 (.split 13 255 65535 (.terminal 13) .skip) .skip)),(.split 3 9 1545 (.split 3 1545 3855 (.split 3 3855 65535 (.terminal 3) .skip) .skip) (.split 9 36873 38505 (.split 9 38505 65535 (.terminal 9) .skip) .skip)),0,[(.terminal 0),(.terminal 4),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
def r118 : Alignment := ⟨(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 289562 (.fork 1754760 (.leaf 1754760) .skip) .skip)),(.fork 1754760 (.fork 1754760 (.fork 1754760 (.leaf 1754760) .skip) .skip) (.fork 680281 (.fork 1754760 (.leaf 1754760) .skip) .skip)),[(.leaf 1754760),(.leaf 219345),.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip,.skip]⟩
theorem ok118 : checkAll (7, 0, 0) c118 = true ∧ follows (7, 0, 0) c118 r118 = true := by decide +kernel
def rows : List Counts := [(0, 0, 1),(0, 0, 2),(0, 0, 3),(0, 0, 4),(0, 0, 5),(0, 0, 6),(0, 0, 7),(0, 1, 0),(0, 1, 1),(0, 1, 2),(0, 1, 3),(0, 1, 4),(0, 1, 5),(0, 1, 6),(0, 2, 0),(0, 2, 1),(0, 2, 2),(0, 2, 3),(0, 2, 4),(0, 2, 5),(0, 3, 0),(0, 3, 1),(0, 3, 2),(0, 3, 3),(0, 3, 4),(0, 4, 0),(0, 4, 1),(0, 4, 2),(0, 4, 3),(0, 5, 0),(0, 5, 1),(0, 5, 2),(0, 6, 0),(0, 6, 1),(0, 7, 0),(1, 0, 0),(1, 0, 1),(1, 0, 2),(1, 0, 3),(1, 0, 4),(1, 0, 5),(1, 0, 6),(1, 1, 0),(1, 1, 1),(1, 1, 2),(1, 1, 3),(1, 1, 4),(1, 1, 5),(1, 2, 0),(1, 2, 1),(1, 2, 2),(1, 2, 3),(1, 2, 4),(1, 3, 0),(1, 3, 1),(1, 3, 2),(1, 3, 3),(1, 4, 0),(1, 4, 1),(1, 4, 2),(1, 5, 0),(1, 5, 1),(1, 6, 0),(2, 0, 0),(2, 0, 1),(2, 0, 2),(2, 0, 3),(2, 0, 4),(2, 0, 5),(2, 1, 0),(2, 1, 1),(2, 1, 2),(2, 1, 3),(2, 1, 4),(2, 2, 0),(2, 2, 1),(2, 2, 2),(2, 2, 3),(2, 3, 0),(2, 3, 1),(2, 3, 2),(2, 4, 0),(2, 4, 1),(2, 5, 0),(3, 0, 0),(3, 0, 1),(3, 0, 2),(3, 0, 3),(3, 0, 4),(3, 1, 0),(3, 1, 1),(3, 1, 2),(3, 1, 3),(3, 2, 0),(3, 2, 1),(3, 2, 2),(3, 3, 0),(3, 3, 1),(3, 4, 0),(4, 0, 0),(4, 0, 1),(4, 0, 2),(4, 0, 3),(4, 1, 0),(4, 1, 1),(4, 1, 2),(4, 2, 0),(4, 2, 1),(4, 3, 0),(5, 0, 0),(5, 0, 1),(5, 0, 2),(5, 1, 0),(5, 1, 1),(5, 2, 0),(6, 0, 0),(6, 0, 1),(6, 1, 0),(7, 0, 0)]
theorem exhaustive : types = rows := by decide +kernel
def Certified (t : Counts) := ∃ c, checkAll t c = true ∧ Fits t c

theorem step {t : Counts} {l : List Counts} {c : ProofData} {r : Alignment} (h : checkAll t c = true ∧ follows t c r = true)
    (k : ∀ u ∈ l, Certified u) : ∀ u ∈ t::l, Certified u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact ⟨c,h.1,compatible h.2⟩
  · exact k _ hu

theorem every : ∀ t ∈ types, Certified t := by
  rw [exhaustive]
  unfold rows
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
  simp

theorem exact_bounds (t : Counts) (ht : t ∈ types)
    (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) :
    IsGreatest (SevenFirst.adaptive t x y) (target t * m3 x y / 96) ∧
    IsGreatest (prechosen t x y) (if available t then m3 x y/3 else 0) := by
  obtain ⟨_,hc,_⟩ := every t ht
  exact both hc x y h

#print axioms every
#print axioms exact_bounds
end SevenFirstAudit
