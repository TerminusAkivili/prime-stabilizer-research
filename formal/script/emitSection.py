"""Produce one independent kernel proof of section coverage per core."""
from pathlib import Path
p=Path(__file__).resolve().parents[1]/'lean/SevenSectionAll.lean'
with p.open('w')as out:
    L=lambda *args:print(*args,file=out)
    L("""import SevenSection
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
""")
    for i in range(69):L(f'theorem ok{i} : check c{i} r{i}.basis = true := by decide +kernel')
    L('theorem all_checked : All (cores 3) := by\n  rw [SevenCores.triple]\n  unfold core3')
    for i in range(69):L(f'  refine add ok{i} result{i} ?_')
    L("""  intro c h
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
end SevenSectionAll""")
