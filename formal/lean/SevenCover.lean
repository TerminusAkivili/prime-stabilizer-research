/- The last step in the computational sieve. Every explicitly enumerated
group passing rank and the necessary logical Pauli test has a transport
from a certified chart. Numerical scores supplied by a generator are never
used to remove a group. -/
import SevenPairs
namespace SevenCover
open SevenSieve SevenHints SevenFlags SevenFlagData

def logical (g : Labels) (q : ℕ) : Prop :=
  0 < q ∧ q < 16384 ∧ ∀ x ∈ g, comm x q = true ∧ x%16384 ≠ q

def entry (g : Labels) (q : ℕ) : ℤ :=
  let a := fastGram (g.map (mul · q))
  if (fastGram g).a == 0 then a.d else a.a
def mass (g : Labels) : ℤ :=
  if (fastGram g).a == 0 then (fastGram g).d else (fastGram g).a

def necessary (g : Labels) : Prop :=
  rankOne (fastGram g) = true ∧
  ∀ q, logical g q → entry g q = 0 ∨ 4*entry g q*entry g q = mass g*mass g

def represented (g : Labels) : Prop :=
  ∃ h ∈ groups, ∃ p, permOK p = true ∧ g.length = 16 ∧
    ∀ x ∈ h, relabel p x ∈ g

theorem excludes {g : Labels} {q : ℕ} (h : forbidden g (fastGram g) q = true) :
    ¬necessary g := by
  intro k
  simp only [forbidden,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hq,hb⟩,hw⟩,hz⟩,hs⟩ := h
  rcases k.2 q ⟨hq,hb,hw⟩ with e|e
  · exact hz e
  · exact hs e

theorem transport {g : Labels} {w : ℕ} (h : listed g w = true) : represented g := by
  unfold listed at h
  dsimp only at h
  split at h
  · exact False.elim (Bool.false_ne_true h)
  · rename_i u e
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at h
    refine ⟨u,List.mem_of_getElem? e,(w-16384)/32,h.1.1,h.1.2,?_⟩
    exact fun x hx => h.2 _ (List.mem_map_of_mem hx)

theorem complete {g : Labels} (h : Good g) (r : necessary g) : represented g := by
  rcases h r.1 with ⟨q,hq⟩|⟨w,hw⟩
  · exact (excludes hq r).elim
  · exact transport hw

def Each : List Labels → List Hints → Prop
  | [],[] => True
  | g::l,h::t => (sectionOK g h = true ∧ ∀ x ∈ test3 g h, Good x) ∧ Each l t
  | _,_ => False

theorem add {g : Labels} {l : List Labels} {h : Hints} {t : List Hints}
    (r : verify3 g h = true) (k : Each l t) : Each (g::l) (h::t) := by
  rw [verify3,Bool.and_eq_true] at r
  exact ⟨⟨r.1,covered r.2⟩,k⟩

theorem each_row {l : List Labels} {t : List Hints} (r : Each l t) :
    ∀ g ∈ l, ∃ h, sectionOK g h = true ∧ ∀ x ∈ test3 g h, Good x := by
  induction l generalizing t with
  | nil => simp
  | cons g l ih =>
    cases t with
    | nil => contradiction
    | cons h t =>
      rw [Each] at r
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨_,r.1⟩
      · exact ih r.2 x hx

end SevenCover
