import SevenSection
import SevenCores
import SevenThird

namespace SevenSectionAll
open SevenSection SevenHints SevenSieve SevenThird SevenFlags SevenCover
set_option maxHeartbeats 0
set_option maxRecDepth 300000

def Solved (c : Labels) : Prop :=
  ∃ h : Hints, check c h.basis = true ∧ verify3 c h = true

def All (l : List Labels) := ∀ c ∈ l, Solved c

theorem add {c : Labels} {l : List Labels} {h : Hints}
    (a : check c h.basis = true) (b : verify3 c h = true) (k : All l) : All (c::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨h,a,b⟩
  · exact k x hx

theorem ok0 : check c0 r0.basis = true := by decide +kernel
theorem ok1 : check c1 r1.basis = true := by decide +kernel
theorem ok2 : check c2 r2.basis = true := by decide +kernel
theorem ok3 : check c3 r3.basis = true := by decide +kernel
theorem ok4 : check c4 r4.basis = true := by decide +kernel
theorem ok5 : check c5 r5.basis = true := by decide +kernel
theorem ok6 : check c6 r6.basis = true := by decide +kernel
theorem ok7 : check c7 r7.basis = true := by decide +kernel
theorem ok8 : check c8 r8.basis = true := by decide +kernel
theorem ok9 : check c9 r9.basis = true := by decide +kernel
theorem ok10 : check c10 r10.basis = true := by decide +kernel
theorem ok11 : check c11 r11.basis = true := by decide +kernel
theorem ok12 : check c12 r12.basis = true := by decide +kernel
theorem ok13 : check c13 r13.basis = true := by decide +kernel
theorem ok14 : check c14 r14.basis = true := by decide +kernel
theorem ok15 : check c15 r15.basis = true := by decide +kernel
theorem ok16 : check c16 r16.basis = true := by decide +kernel
theorem ok17 : check c17 r17.basis = true := by decide +kernel
theorem ok18 : check c18 r18.basis = true := by decide +kernel
theorem ok19 : check c19 r19.basis = true := by decide +kernel
theorem ok20 : check c20 r20.basis = true := by decide +kernel
theorem ok21 : check c21 r21.basis = true := by decide +kernel
theorem ok22 : check c22 r22.basis = true := by decide +kernel
theorem ok23 : check c23 r23.basis = true := by decide +kernel
theorem ok24 : check c24 r24.basis = true := by decide +kernel
theorem ok25 : check c25 r25.basis = true := by decide +kernel
theorem ok26 : check c26 r26.basis = true := by decide +kernel
theorem ok27 : check c27 r27.basis = true := by decide +kernel
theorem ok28 : check c28 r28.basis = true := by decide +kernel
theorem ok29 : check c29 r29.basis = true := by decide +kernel
theorem ok30 : check c30 r30.basis = true := by decide +kernel
theorem ok31 : check c31 r31.basis = true := by decide +kernel
theorem ok32 : check c32 r32.basis = true := by decide +kernel
theorem ok33 : check c33 r33.basis = true := by decide +kernel
theorem ok34 : check c34 r34.basis = true := by decide +kernel
theorem ok35 : check c35 r35.basis = true := by decide +kernel
theorem ok36 : check c36 r36.basis = true := by decide +kernel
theorem ok37 : check c37 r37.basis = true := by decide +kernel
theorem ok38 : check c38 r38.basis = true := by decide +kernel
theorem ok39 : check c39 r39.basis = true := by decide +kernel
theorem ok40 : check c40 r40.basis = true := by decide +kernel
theorem ok41 : check c41 r41.basis = true := by decide +kernel
theorem ok42 : check c42 r42.basis = true := by decide +kernel
theorem ok43 : check c43 r43.basis = true := by decide +kernel
theorem ok44 : check c44 r44.basis = true := by decide +kernel
theorem ok45 : check c45 r45.basis = true := by decide +kernel
theorem ok46 : check c46 r46.basis = true := by decide +kernel
theorem ok47 : check c47 r47.basis = true := by decide +kernel
theorem ok48 : check c48 r48.basis = true := by decide +kernel
theorem ok49 : check c49 r49.basis = true := by decide +kernel
theorem ok50 : check c50 r50.basis = true := by decide +kernel
theorem ok51 : check c51 r51.basis = true := by decide +kernel
theorem ok52 : check c52 r52.basis = true := by decide +kernel
theorem ok53 : check c53 r53.basis = true := by decide +kernel
theorem ok54 : check c54 r54.basis = true := by decide +kernel
theorem ok55 : check c55 r55.basis = true := by decide +kernel
theorem ok56 : check c56 r56.basis = true := by decide +kernel
theorem ok57 : check c57 r57.basis = true := by decide +kernel
theorem ok58 : check c58 r58.basis = true := by decide +kernel
theorem ok59 : check c59 r59.basis = true := by decide +kernel
theorem ok60 : check c60 r60.basis = true := by decide +kernel
theorem ok61 : check c61 r61.basis = true := by decide +kernel
theorem ok62 : check c62 r62.basis = true := by decide +kernel
theorem ok63 : check c63 r63.basis = true := by decide +kernel
theorem ok64 : check c64 r64.basis = true := by decide +kernel
theorem ok65 : check c65 r65.basis = true := by decide +kernel
theorem ok66 : check c66 r66.basis = true := by decide +kernel
theorem ok67 : check c67 r67.basis = true := by decide +kernel
theorem ok68 : check c68 r68.basis = true := by decide +kernel
theorem all_checked : All (cores 3) := by
  rw [SevenCores.triple]
  unfold core3
  refine add ok0 result0 ?_
  refine add ok1 result1 ?_
  refine add ok2 result2 ?_
  refine add ok3 result3 ?_
  refine add ok4 result4 ?_
  refine add ok5 result5 ?_
  refine add ok6 result6 ?_
  refine add ok7 result7 ?_
  refine add ok8 result8 ?_
  refine add ok9 result9 ?_
  refine add ok10 result10 ?_
  refine add ok11 result11 ?_
  refine add ok12 result12 ?_
  refine add ok13 result13 ?_
  refine add ok14 result14 ?_
  refine add ok15 result15 ?_
  refine add ok16 result16 ?_
  refine add ok17 result17 ?_
  refine add ok18 result18 ?_
  refine add ok19 result19 ?_
  refine add ok20 result20 ?_
  refine add ok21 result21 ?_
  refine add ok22 result22 ?_
  refine add ok23 result23 ?_
  refine add ok24 result24 ?_
  refine add ok25 result25 ?_
  refine add ok26 result26 ?_
  refine add ok27 result27 ?_
  refine add ok28 result28 ?_
  refine add ok29 result29 ?_
  refine add ok30 result30 ?_
  refine add ok31 result31 ?_
  refine add ok32 result32 ?_
  refine add ok33 result33 ?_
  refine add ok34 result34 ?_
  refine add ok35 result35 ?_
  refine add ok36 result36 ?_
  refine add ok37 result37 ?_
  refine add ok38 result38 ?_
  refine add ok39 result39 ?_
  refine add ok40 result40 ?_
  refine add ok41 result41 ?_
  refine add ok42 result42 ?_
  refine add ok43 result43 ?_
  refine add ok44 result44 ?_
  refine add ok45 result45 ?_
  refine add ok46 result46 ?_
  refine add ok47 result47 ?_
  refine add ok48 result48 ?_
  refine add ok49 result49 ?_
  refine add ok50 result50 ?_
  refine add ok51 result51 ?_
  refine add ok52 result52 ?_
  refine add ok53 result53 ?_
  refine add ok54 result54 ?_
  refine add ok55 result55 ?_
  refine add ok56 result56 ?_
  refine add ok57 result57 ?_
  refine add ok58 result58 ?_
  refine add ok59 result59 ?_
  refine add ok60 result60 ?_
  refine add ok61 result61 ?_
  refine add ok62 result62 ?_
  refine add ok63 result63 ?_
  refine add ok64 result64 ?_
  refine add ok65 result65 ?_
  refine add ok66 result66 ?_
  refine add ok67 result67 ?_
  refine add ok68 result68 ?_
  intro c h
  contradiction

theorem every_extension (c : Labels) (hc : c ∈ cores 3) (u : ℕ)
    (hu : u < 16384) (commutes : ∀ a ∈ c, SevenSieve.comm u a = true)
    (hi : u ∉ xspan (unsigned c)) :
    ∃ a ∈ xspan (unsigned c), ∃ v, a ^^^ v = u ∧
      ∀ t ∈ signs v, necessary (extend (span c) t) → represented (extend (span c) t) := by
  obtain ⟨h,k,z⟩ := all_checked c hc
  obtain ⟨a,ha,v,_,e,m⟩ := represented_coset (h := h) k hu commutes hi
  rw [verify3,Bool.and_eq_true] at z
  exact ⟨a,ha,v,e,fun t ht => complete (covered z.2 _ (m t ht))⟩

#print axioms every_extension
end SevenSectionAll
