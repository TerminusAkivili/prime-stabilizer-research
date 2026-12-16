/- Geometric normalization of two additional rows on the six-site core.
The assumptions encode the two row sums on its support, orthogonal
commutation and independence modulo the two constant rows. -/
import SevenColumns

namespace SevenNormalize
open SevenColumns

structure IndependentPair (p : ℕ) (l : List ℕ) (t : ℕ) : Prop where
  size : l.length = 5
  support : small (p::l)
  outside : t < 16
  sums : xs (p::l) = 0
  orthogonal : xs ((p::l).map cross) = cross t
  independent : ∀ r ∈ ([1,2,3] : List ℕ), row r t ≠ 0 ∨ ∃ x ∈ l, row r x ≠ row r p

def shifted (p t : ℕ) (l : List ℕ) := trans (act t p) (l.map (act t))
def ordered (p t : ℕ) (l : List ℕ) :=
  (shifted p t l).mergeSort (fun a b => decide (a ≤ b))

theorem sorted_perm (p t : ℕ) (l : List ℕ) :
    (ordered p t l).Perm (shifted p t l) :=
  List.mergeSort_perm _ _

theorem ordered_chain (p t : ℕ) (l : List ℕ) :
    List.Pairwise (· ≤ ·) (ordered p t l) := by
  have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; exact fun _ _ _ => le_trans) (by simp; exact le_total) (shifted p t l)
  simpa [ordered] using h

theorem zero_action {t : ℕ} (ht : t < 16) : act t 0 = 0 := by
  simpa using lin (x := 0) (y := 0) ht (by decide) (by decide)

theorem normalized {p t : ℕ} {l : List ℕ} (s : IndependentPair p l t) :
    small (ordered p t l) ∧ (ordered p t l).length = 5 ∧
    xs (ordered p t l) = 0 ∧ xs ((ordered p t l).map cross) = cross (act t t) ∧
    (∀ r ∈ ([1,2,3] : List ℕ), ∃ x ∈ (act t t :: ordered p t l), row r x ≠ 0) := by
  have ht := s.outside
  have hp := s.support p (.head _)
  have u := (pres ht hp).1
  have k := sorted_perm p t l
  have a : small ((p::l).map (act t)) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (pres ht (s.support j hj)).1
  have b : xs ((p::l).map (act t)) = 0 := by
    rw [xor_map s.support (zero_action ht) (fun _ hx _ hy => lin ht hx hy),
      s.sums,zero_action ht]
  have c : xs (((p::l).map (act t)).map cross) = cross (act t t) := by
    rw [(pres ht ht).2,← s.orthogonal,List.map_map]
    refine congrArg xs (List.map_congr_left ?_)
    exact fun x hx => (pres ht (s.support x hx)).2
  have e := translate a (by simp [s.size]) u b
  have eq : trans (act t p) ((p::l).map (act t)) = 0 :: shifted p t l := by
    simp [SevenColumns.trans,shifted]
  rw [eq] at e
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    have h := k.mem_iff.mp hx
    unfold shifted SevenColumns.trans at h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Nat.xor_lt_two_pow (n := 4) (a j (.tail _ hj)) u
  · simp [ordered,shifted,SevenColumns.trans,s.size]
  · rw [xs_perm k]
    simpa [xs] using e.1
  · rw [xs_perm (k.map cross)]
    have w := e.2.trans c
    change cross 0 ^^^ xs ((shifted p t l).map cross) = _ at w
    rwa [show cross 0 = 0 by decide,Nat.zero_xor] at w
  · intro r hr
    obtain ⟨j,hj,ren⟩ := reindex ht hr
    rcases s.independent j hj with v|⟨x,hx,v⟩
    · exact ⟨_,.head _,by rwa [ren _ ht]⟩
    · have xb := s.support x (.tail _ hx)
      refine ⟨act t x ^^^ act t p,List.mem_cons.mpr (.inr (k.mem_iff.mpr ?_)),?_⟩
      · exact List.mem_map.mpr ⟨_,List.mem_map_of_mem hx,rfl⟩
      · exact row_ne hr (pres ht xb).1 u (by rwa [ren _ xb,ren _ hp])

theorem length_five (l : List ℕ) (n : l.length = 5) :
    ∃ a b c d e, l = [a,b,c,d,e] := by
  cases l with
  | nil => simp at n
  | cons a l =>
    cases l with
    | nil => simp at n
    | cons b l =>
      cases l with
      | nil => simp at n
      | cons c l =>
        cases l with
        | nil => simp at n
        | cons d l =>
          cases l with
          | nil => simp at n
          | cons e l =>
            simp at n
            exact ⟨_,_,_,_,_,by rw [n]⟩

theorem fifth {a b c d e : ℕ} (h : xs [a,b,c,d,e] = 0) :
    a ^^^ b ^^^ c ^^^ d = e := by
  have t : (a ^^^ b ^^^ c ^^^ d) ^^^ e = 0 := by
    simpa [xs,Nat.xor_assoc] using h
  calc
    _ = (a ^^^ b ^^^ c ^^^ d) ^^^ e ^^^ e := by rw [Nat.xor_assoc _ e e,Nat.xor_self,Nat.xor_zero]
    _ = e := by rw [t,Nat.zero_xor]

#print axioms normalized
end SevenNormalize
