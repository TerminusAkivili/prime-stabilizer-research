/- The three masks can be sorted simultaneously without changing
their weights, pairwise intersection sizes, or equality relations. -/
import SevenAxis
namespace SevenSites
open SevenOdd SevenAxis SevenBits SevenFlags SevenSieve

set_option maxHeartbeats 4000000

def digits (w : ℕ) := [bit w 0,bit w 1,bit w 2,bit w 3,bit w 4,bit w 5,bit w 6]

theorem bit_and (w z j : ℕ) : bit (w &&& z) j = bit w j * bit z j := by
  change (w &&& z)/2^j % 2^1 = w/2^j % 2^1 * (z/2^j % 2^1)
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one (w/2^j) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (z/2^j) with k|k <;> rw [h,k] <;> decide

theorem count_pair (w z : ℕ) :
    wt (w &&& z) = (List.zipWith (· * ·) (digits w) (digits z)).sum := by
  simp only [digits,wt,bit_and,List.zipWith,List.sum_cons,List.sum_nil]
  omega

theorem sorted_cons {a b n x : ℕ} {l : List ℕ}
    (ha : a ≤ x) (hb : x < b) (k : l ∈ sorted n x b) :
    x::l ∈ sorted (n+1) a b := by
  rw [sorted]
  refine List.mem_flatMap.mpr ⟨x-a,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le ha]
  exact List.mem_map_of_mem k

def site (a b c j : ℕ) := bit a j + 2*bit b j + 4*bit c j
def sites (a b c : ℕ) := (List.range 7).map (site a b c)
def ordered (l : List ℕ) := l.mergeSort (fun a b => decide (a ≤ b))

theorem small (a b c j : ℕ) : site a b c j < 8 := by
  unfold site bit; omega

theorem fields (a b c j : ℕ) :
    bit (site a b c j) 0 = bit a j ∧ bit (site a b c j) 1 = bit b j ∧
    bit (site a b c j) 2 = bit c j := by
  norm_num [site,bit]
  omega

theorem reconstruct (a b c : ℕ) (ha : a < 128) (hb : b < 128) (hc : c < 128) :
    support (sites a b c) 0 = a ∧ support (sites a b c) 1 = b ∧ support (sites a b c) 2 = c := by
  rw [sites,show List.range 7 = [0,1,2,3,4,5,6] by decide]
  simp only [support,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
    (fields _ _ _ _).1,(fields _ _ _ _).2.1,(fields _ _ _ _).2.2]
  norm_num [bit]
  omega

theorem length7 {l : List ℕ} (h : l.length = 7) :
    ∃ a b c d e f g, l = [a,b,c,d,e,f,g] := by
  rcases l with _|⟨a,l⟩ <;> try (simp at h; done)
  rcases l with _|⟨b,l⟩ <;> try (simp at h; done)
  rcases l with _|⟨c,l⟩ <;> try (simp at h; done)
  rcases l with _|⟨d,l⟩ <;> try (simp at h; done)
  rcases l with _|⟨e,l⟩ <;> try (simp at h; done)
  rcases l with _|⟨f,l⟩ <;> try (simp at h; done)
  rcases l with _|⟨g,l⟩ <;> try (simp at h; done)
  simp at h
  exact ⟨_,_,_,_,_,_,_,by rw [h]⟩

theorem read {l : List ℕ} (h : l.length = 7) (j : ℕ) :
    digits (support l j) = l.map (fun i => bit i j) := by
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ := length7 h
  norm_num [support,digits,bit]
  omega

theorem exact_digits {x y : ℕ} (hx : x < 128) (hy : y < 128) (h : digits x = digits y) :
    x = y := by
  norm_num [digits,bit] at h
  omega

theorem size {l : List ℕ} (h : l.length = 7) (i : ℕ) : support l i < 128 := by
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ := length7 h
  norm_num [support,bit]
  omega

theorem in_sorted {l : List ℕ} {a : ℕ} (h : l.Pairwise (· ≤ ·)) (hb : ∀ x ∈ l, a ≤ x ∧ x < 8) :
    l ∈ sorted l.length a 8 := by
  induction l generalizing a with
  | nil => simp [sorted]
  | cons x l ih =>
    obtain ⟨u,v⟩ := hb x (.head _)
    exact sorted_cons u v (ih (List.pairwise_cons.mp h).2 fun t ht =>
      ⟨(List.pairwise_cons.mp h).1 t ht,(hb t (.tail _ ht)).2⟩)

theorem perm_sorted (a b c : ℕ) :
    (ordered (sites a b c)).Perm (sites a b c) ∧ ordered (sites a b c) ∈ sorted 7 0 8 := by
  let l := sites a b c
  have r : (ordered l).Perm l := List.mergeSort_perm _ _
  have h : List.Pairwise (· ≤ ·) (ordered l) := by
    have p := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by simp; exact fun _ _ _ => le_trans) (by simp; exact le_total) l
    simpa [ordered] using p
  have e : (ordered l).length = 7 := by rw [r.length_eq]; simp [l,sites]
  have u : ∀ x ∈ ordered l, 0 ≤ x ∧ x < 8 := by
    intro x hx
    have k := r.mem_iff.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    exact ⟨Nat.zero_le _,small _ _ _ _⟩
  exact ⟨r,by simpa only [e] using in_sorted h u⟩

theorem weight (x : ℕ) : wt x = (digits x).sum := by
  simp only [wt,digits,List.sum_cons,List.sum_nil]
  omega

theorem wt_perm {s t : List ℕ} (hs : s.length = 7) (k : s.Perm t) (j : ℕ) :
    wt (support s j) = wt (support t j) := by
  have ht := k.length_eq.symm.trans hs
  rw [weight,weight,read hs,read ht]
  exact (k.map _).sum_eq

theorem zip (s : List ℕ) (i j : ℕ) :
    List.zipWith (· * ·) (s.map (fun x => bit x i)) (s.map (fun x => bit x j)) =
      s.map (fun x => bit x i * bit x j) := by
  induction s with
  | nil => rfl
  | cons a s h =>
    simp only [List.map_cons,List.zipWith,h]

theorem intersection {s t : List ℕ} (hs : s.length = 7) (k : s.Perm t) (i j : ℕ) :
    wt (support s i &&& support s j) = wt (support t i &&& support t j) := by
  have ht := k.length_eq.symm.trans hs
  rw [count_pair,count_pair,read hs,read hs,read ht,read ht,zip,zip]
  exact (k.map _).sum_eq

theorem equal_masks {s t : List ℕ} (hs : s.length = 7) (k : s.Perm t) (i j : ℕ)
    (e : support s i = support s j) : support t i = support t j := by
  have ht := k.length_eq.symm.trans hs
  have w := congrArg digits e
  rw [read hs,read hs,List.map_inj_left] at w
  apply exact_digits (size ht i) (size ht j)
  rw [read ht,read ht,List.map_inj_left]
  exact fun x hx => w x (k.mem_iff.mpr hx)

theorem wt_pos {x : ℕ} (hx : x < 128) (he : x ≠ 0) : 0 < wt x := by
  norm_num [wt,bit]
  omega

#print axioms intersection
end SevenSites
