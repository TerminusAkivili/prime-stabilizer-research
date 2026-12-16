/- Two different prime dimensions. Rows and columns are tested in the
   computational bases and after one Fourier transform of the smaller site. -/
import Collision
open Finset
namespace DistinctPrimes
noncomputable section
variable {P Q : Type} [Fintype P] [Fintype Q] {m n : ℕ}

structure Flat {I : Type} (n : ℕ) (u : I → ℂ) : Prop where
  support : ∀ i j, i ≠ j → u i ≠ 0 → u j ≠ 0 → ∀ k, u k ≠ 0
  shape : ∀ i j, u i ≠ 0 → u j ≠ 0 → ‖u i‖ = ‖u j‖
  phase : ∀ i j, u i ≠ 0 → u j ≠ 0 → u i ^ n = u j ^ n

def trans (U : P → P → ℂ) (f : P → Q → ℂ) (s : P) (y : Q) :=
  ∑ i, U s i * f i y

variable (U : P → P → ℂ) (f : P → Q → ℂ)
variable (unit : ∀ s i, ‖U s i‖ = 1)
variable (parseval : ∀ v : P → ℂ, ∑ s, ‖∑ i, U s i * v i‖^2 =
  Fintype.card P * ∑ i, ‖v i‖^2)
variable (rows : ∀ x, Flat n (f x)) (cols : ∀ y, Flat m (fun x => f x y))
variable (fourier : ∀ s, Flat n (trans U f s))

omit [Fintype P] [Fintype Q] in
theorem powers (cop : Nat.Coprime n m) (z : ℂ) (a : z^n=1) (b : z^m=1) : z=1 := by
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)
  rw [cop.gcd_eq_one] at h
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h)

include rows cols in
omit [Fintype P] [Fintype Q] in
theorem filled (cop : Nat.Coprime n m) (all : ∀ i j, f i j ≠ 0) (i k : P) (j l : Q) :
    f i j*f k l=f i l*f k j := by
  apply (div_eq_one_iff_eq (mul_ne_zero (all _ _) (all _ _))).mp
  apply powers cop
  · rw [div_pow,mul_pow,mul_pow,
      (rows i).phase j l (all _ _) (all _ _),(rows k).phase l j (all _ _) (all _ _)]
    exact div_self (mul_ne_zero (pow_ne_zero _ (all _ _)) (pow_ne_zero _ (all _ _)))
  · have r : f i j^m=f k j^m := (cols j).phase i k (all _ _) (all _ _)
    have t : f k l^m=f i l^m := (cols l).phase k i (all _ _) (all _ _)
    rw [div_pow,mul_pow,mul_pow,r,t,mul_comm (f k j ^ m)]
    exact div_self (mul_ne_zero (pow_ne_zero _ (all _ _)) (pow_ne_zero _ (all _ _)))

include unit in
omit [Fintype Q] in
theorem single (y : Q) (i : P) (unique : ∀ k, k ≠ i → f k y=0) (s : P) :
    ‖trans U f s y‖ = ‖f i y‖ := by
  rw [trans,sum_eq_single i]
  · rw [norm_mul,unit,one_mul]
  · intro k _ h; simp [unique k h]
  · simp

include unit rows cols fourier in
theorem full_column (size : Fintype.card P < Fintype.card Q)
    (i k : P) (j l : Q) (ne : i ≠ k) (diff : j ≠ l)
    (a : f i j ≠ 0) (b : f k l ≠ 0) : ∃ y, ∀ x, f x y ≠ 0 := by
  by_contra fail
  have uniq (x : P) (y : Q) (nz : f x y ≠ 0) (v : P) (h : v ≠ x) : f v y = 0 := by
    by_contra h0
    exact fail ⟨y,(cols y).support v x h h0 nz⟩
  have save (x : P) (y : Q) (nz : f x y ≠ 0) : trans U f i y ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [single U f unit y x (uniq x y nz)]
    exact norm_ne_zero_iff.mpr nz
  have hit := (fourier i).support j l diff (save i j a) (save k l b)
  have active (y : Q) : ∃ x, f x y ≠ 0 := by
    by_contra! h
    exact hit y (by simp [trans,h])
  choose v hv using active
  have hinj : Function.Injective v := by
    intro r s e
    by_contra d
    have H := (rows (v r)).support r s d (hv r) (by rw [e]; exact hv s)
    have vi : v r = i := by
      by_contra h
      exact H j (uniq i j a _ h)
    have vk : v r = k := by
      by_contra h
      exact H l (uniq k l b _ h)
    exact ne (vi.symm.trans vk)
  exact (not_lt.mpr (Fintype.card_le_of_injective _ hinj)) size


include unit rows cols fourier parseval in
theorem no_cross (size : Fintype.card P < Fintype.card Q) (hp : 1 < Fintype.card P)
    (x : P) (y : Q) (row : ∀ v, f x v ≠ 0) (col : ∀ u, f u y ≠ 0) :
    ∀ i j, f i j ≠ 0 := by
  classical
  intro i j hole
  have single_row (u : P) (d : u ≠ x) (v : Q) (e : v ≠ y) : f u v = 0 := by
    by_contra h
    have all := (rows u).support v y e h (col u)
    exact (cols j).support u x d (all j) (row j) i hole
  have ne (s : P) (v : Q) (e : v ≠ y) : ‖trans U f s v‖ = ‖f x y‖ :=
    (single U f unit v x (fun u d => single_row u d v e) s).trans
      ((rows x).shape v y (row v) (row y))
  obtain ⟨r,t,hr,ht,d⟩ := one_lt_card_iff.mp (show 1 < (univ.erase y).card by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have ny := (mem_erase.mp hr).1
  have nz (s : P) (v : Q) (e : v ≠ y) : trans U f s v ≠ 0 :=
    norm_ne_zero_iff.mp ((ne s v e).symm ▸ (norm_ne_zero_iff.mpr (row y)))
  have spec (s : P) : ‖trans U f s y‖ = ‖f x y‖ := by
    have a := (fourier s).support r t d (nz s r ny) (nz s t (mem_erase.mp ht).1) y
    exact ((fourier s).shape y r a (nz s r ny)).trans (ne s r ny)
  have orig (u : P) : ‖f u y‖ = ‖f x y‖ := (cols y).shape u x (col u) (col x)
  have v : (∑ s, ‖trans U f s y‖^2) =
      Fintype.card P * ∑ u, ‖f u y‖^2 := parseval (fun u => f u y)
  simp only [spec,orig,sum_const,card_univ,nsmul_eq_mul] at v
  have pos : 1 < (Fintype.card P:ℝ) := by exact_mod_cast hp
  have pos2 : 0 < ‖f x y‖ := norm_pos_iff.mpr (row y)
  exact (ne_of_lt (lt_mul_of_one_lt_left (by positivity) pos)) v

include unit rows cols fourier parseval in
theorem product (size : Fintype.card P < Fintype.card Q) (hp : 1 < Fintype.card P)
    (cop : Nat.Coprime n m) (nz : ∃ i j, f i j ≠ 0) :
    ∃ (a : P → ℂ) (b : Q → ℂ), (∀ i j, f i j = a i * b j) ∧
      (∃ y, a = fun x => f x y) ∧ (∃ x c, c ≠ 0 ∧ b = fun y => f x y / c) := by
  obtain ⟨i,j,hij⟩ := nz
  have full (x z : P) (y v : Q) (h : f x y ≠ 0) (h' : f z v ≠ 0)
      (dx : x ≠ z) (dy : y ≠ v) : ∀ u w, f u w ≠ 0 := by
    obtain ⟨k,hk⟩ := full_column U f unit rows cols fourier size x z y v dx dy h h'
    by_cases e : y = k
    · exact no_cross U f unit parseval rows cols fourier size hp z k
        ((rows z).support v k (by exact e ▸ dy.symm) h' (hk z)) hk
    · exact no_cross U f unit parseval rows cols fourier size hp x k
        ((rows x).support y k e h (hk x)) hk
  refine ⟨(fun x => f x j),(fun y => f i y / f i j),?_,⟨j,rfl⟩,⟨i,f i j,hij,rfl⟩⟩
  intro k l
  dsimp
  rw [← mul_div_assoc,eq_div_iff hij]
  by_cases all : ∀ x y, f x y ≠ 0
  · exact filled f rows cols cop all k i l j
  by_cases d : k=i
  · subst k; ring
  by_cases e : l=j
  · subst l; ring
  have z : f k l=0 := by by_contra h; exact all (full k i l j h hij d e)
  rw [z,zero_mul,eq_comm,mul_eq_zero]
  by_contra! bad
  exact all (full k i j l bad.1 bad.2 d (Ne.symm e))

end
end DistinctPrimes
#print axioms DistinctPrimes.product

