/- Completeness in the column model for the two additional signed checks.
There is no assumption of sorted inputs or a particular choice of row basis. -/
import SevenPacked

namespace SevenPairAll
open SevenColumns SevenPacked SevenNormalize SevenSieve SevenPairs SevenCover SevenComplete

theorem sorted_cons {a b n x : ℕ} {l : List ℕ}
    (ha : a ≤ x) (hb : x < b) (k : l ∈ sorted n x b) :
    x::l ∈ sorted (n+1) a b := by
  rw [sorted]
  refine List.mem_flatMap.mpr ⟨x-a,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le ha]
  exact List.mem_map_of_mem k

theorem trial_index {a b : ℕ} (hab : a ≤ b) (hb : b < 16) :
    (a,b) ∈ indices := by
  unfold indices
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨b-a,List.mem_range.mpr (by omega),
    Prod.ext rfl (Nat.sub_add_cancel hab)⟩

def first (a b c d e t : ℕ) := label a b c d e t
def second (a b c d e t : ℕ) :=
  label (a/4) (b/4) (c/4) (d/4) (e/4) (t/4)

def Handles (a b c d e t : ℕ) : Prop :=
  ∀ u ∈ signs (first a b c d e t), ∀ v ∈ signs (second a b c d e t),
    let g := extend (extend (span sixCore) u) v
    necessary g → represented g

theorem reduced {a b c d e t : ℕ}
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) (h₄ : d ≤ e) (h₅ : e < 16)
    (ht : t < 16) (hcase : t ∈ cases7)
    (hs : xs [a,b,c,d,e] = 0)
    (hc : xs ([a,b,c,d,e].map cross) = cross t)
    (hi : ∀ r ∈ ([1,2,3] : List ℕ), ∃ x ∈ [t,a,b,c,d,e], row r x ≠ 0) :
    Handles a b c d e t := by
  let x := first a b c d e t
  let y := second a b c d e t
  have hz : x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y :=
    SevenPacked.independent (by omega : a < 16) (by omega : b < 16)
      (by omega : c < 16) (by omega : d < 16) h₅ ht hi
  have ok : SevenSieve.comm x y = true := commute_pair _ _ _ _ _ _ hc
  have hp : (x,y) ∈ pairs a b c d := by
    unfold pairs
    rw [fifth hs]
    simp only [if_neg (not_lt_of_ge h₄)]
    refine List.mem_filterMap.mpr ⟨t,hcase,?_⟩
    change (if x != 0 && y != 0 && x != y && SevenSieve.comm x y then
      some (x,y) else none) = some (x,y)
    rw [if_pos]
    simp [hz,ok]
  have hcd : [c,d] ∈ sorted 2 b 16 := by
    apply sorted_cons h₂ (by omega)
    apply sorted_cons h₃ (by omega)
    simp [sorted]
  intro u hu v hv
  apply rank_two _ (trial_index h₁ (by omega))
  apply List.mem_flatMap.mpr
  refine ⟨(x,y),List.mem_flatMap.mpr ⟨[c,d],hcd,hp⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨_,hu,List.mem_map_of_mem hv⟩

theorem every_pair {p t : ℕ} {l : List ℕ} (s : IndependentPair p l t) :
    matrix t ∈ matrices ∧ act t t ∈ cases7 ∧
    ∃ a b c d e, ordered p t l = [a,b,c,d,e] ∧ Handles a b c d e (act t t) := by
  obtain ⟨m,ht⟩ := select t s.outside
  refine ⟨m,ht,?_⟩
  obtain ⟨h,n,u,k,j⟩ := normalized s
  obtain ⟨a,b,c,d,e,q⟩ := length_five _ n
  refine ⟨a,b,c,d,e,q,?_⟩
  have z := ordered_chain p t l
  rw [q] at h u k j z
  have top : e < 16 := h e (by simp)
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at z
  exact reduced z.1.1 z.2.1.1 z.2.2.1.1 z.2.2.2.1 top
    (pres s.outside s.outside).1 ht u k j

#print axioms every_pair
end SevenPairAll
