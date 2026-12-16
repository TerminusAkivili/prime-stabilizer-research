/- Coverage of the finite signed-core search. This module does not
assume the contents of any maximization table to discard candidate groups. -/
import SevenThird
import SevenSecond
import SevenCover
import SevenCores
import SevenFlagAudit

namespace SevenComplete
open SevenThird SevenPairs SevenSieve SevenHints SevenFlags SevenCover SevenGame
set_option maxRecDepth 300000
set_option maxHeartbeats 0

theorem all_triples : Each (cores 3) all3 := by
  rw [SevenCores.triple]
  unfold core3 all3
  refine SevenCover.add result0 ?_
  refine SevenCover.add result1 ?_
  refine SevenCover.add result2 ?_
  refine SevenCover.add result3 ?_
  refine SevenCover.add result4 ?_
  refine SevenCover.add result5 ?_
  refine SevenCover.add result6 ?_
  refine SevenCover.add result7 ?_
  refine SevenCover.add result8 ?_
  refine SevenCover.add result9 ?_
  refine SevenCover.add result10 ?_
  refine SevenCover.add result11 ?_
  refine SevenCover.add result12 ?_
  refine SevenCover.add result13 ?_
  refine SevenCover.add result14 ?_
  refine SevenCover.add result15 ?_
  refine SevenCover.add result16 ?_
  refine SevenCover.add result17 ?_
  refine SevenCover.add result18 ?_
  refine SevenCover.add result19 ?_
  refine SevenCover.add result20 ?_
  refine SevenCover.add result21 ?_
  refine SevenCover.add result22 ?_
  refine SevenCover.add result23 ?_
  refine SevenCover.add result24 ?_
  refine SevenCover.add result25 ?_
  refine SevenCover.add result26 ?_
  refine SevenCover.add result27 ?_
  refine SevenCover.add result28 ?_
  refine SevenCover.add result29 ?_
  refine SevenCover.add result30 ?_
  refine SevenCover.add result31 ?_
  refine SevenCover.add result32 ?_
  refine SevenCover.add result33 ?_
  refine SevenCover.add result34 ?_
  refine SevenCover.add result35 ?_
  refine SevenCover.add result36 ?_
  refine SevenCover.add result37 ?_
  refine SevenCover.add result38 ?_
  refine SevenCover.add result39 ?_
  refine SevenCover.add result40 ?_
  refine SevenCover.add result41 ?_
  refine SevenCover.add result42 ?_
  refine SevenCover.add result43 ?_
  refine SevenCover.add result44 ?_
  refine SevenCover.add result45 ?_
  refine SevenCover.add result46 ?_
  refine SevenCover.add result47 ?_
  refine SevenCover.add result48 ?_
  refine SevenCover.add result49 ?_
  refine SevenCover.add result50 ?_
  refine SevenCover.add result51 ?_
  refine SevenCover.add result52 ?_
  refine SevenCover.add result53 ?_
  refine SevenCover.add result54 ?_
  refine SevenCover.add result55 ?_
  refine SevenCover.add result56 ?_
  refine SevenCover.add result57 ?_
  refine SevenCover.add result58 ?_
  refine SevenCover.add result59 ?_
  refine SevenCover.add result60 ?_
  refine SevenCover.add result61 ?_
  refine SevenCover.add result62 ?_
  refine SevenCover.add result63 ?_
  refine SevenCover.add result64 ?_
  refine SevenCover.add result65 ?_
  refine SevenCover.add result66 ?_
  refine SevenCover.add result67 ?_
  refine SevenCover.add result68 ?_
  exact True.intro

theorem rank_three :
    ∀ c ∈ cores 3, ∃ h, sectionOK c h = true ∧
      ∀ g ∈ test3 c h, necessary g → represented g := by
  intro c hc
  obtain ⟨t,ok,e⟩ := each_row all_triples c hc
  exact ⟨t,ok,fun g hg => complete (e g hg)⟩

theorem rank_two :
    ∀ q ∈ indices, ∀ g ∈ trials q.1 q.2, necessary g → represented g :=
  fun q hq g hg => complete (SevenSecond.cover q hq g hg)

theorem validated {g : Labels} (h : represented g) :
    ∃ a ∈ SevenFlagData.groups, ∃ p, permOK p = true ∧
    (∀ u ∈ a, relabel p u ∈ g) ∧ chart a = true ∧
    gram a = potential SevenFlagData.table (key (tokens a) full 0) ∧
    (fixedForm SevenFlagData.table (tokens a)).below (.scalar 32) = true ∧
    adaptiveCheck SevenFlagData.table (tokens a) = true := by
  obtain ⟨a,ha,p,hp,_,gx⟩ := h
  have v := List.all_eq_true.mp SevenFlagAudit.all_valid a ha
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨a,ha,p,hp,gx,v.1.1.1,v.1.1.2,v.1.2,v.2⟩

#print axioms rank_three
#print axioms rank_two
#print axioms validated
end SevenComplete
