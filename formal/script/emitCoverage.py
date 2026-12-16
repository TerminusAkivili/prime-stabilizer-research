"""Assemble the core coverage proof and the two conditional flag bounds."""
from pathlib import Path
out=Path(__file__).resolve().parents[1]/'lean/SevenComplete.lean'
with out.open('w')as f:
    L=lambda *a:print(*a,file=f)
    L("""/- Coverage of the finite signed-core search. This module does not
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
  unfold core3 all3""")
    for j in range(69):L(f'  refine SevenCover.add result{j} ?_')
    L("""  exact True.intro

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
end SevenComplete""")
