/- Check coverage of every commuting unsigned word by the eight basis
labels in a rank-three section. A paired syndrome splits the 14-bit lookup
into two seven-bit lookups. Membership uses an exact bit set. -/
import SevenCover
namespace SevenSection
open SevenFlags SevenBits SevenSieve SevenHints SevenCover

def stamp (l : Labels) := l.foldr (fun v m => (1 <<< v) ||| m) (0:ℕ)

theorem bit_iff (l : Labels) (x : ℕ) : (stamp l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [stamp]
  | cons a l h =>
    change ((1 <<< a) ||| stamp l).testBit x = true ↔ _
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,h,List.mem_cons,eq_comm (a := a)]

theorem snoc {x a : ℕ} {l : Labels} :
    x ∈ xspan (l ++ [a]) ↔ x ∈ xspan l ∨ ∃ y ∈ xspan l, y ^^^ a = x := by
  simp [xspan,List.foldl_append]

theorem span_zero (l : Labels) : ∃ t, xspan l = 0::t := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[],rfl⟩
  | append_singleton l a h =>
    obtain ⟨t,h⟩ := h
    have c : xspan (l ++ [a]) = xspan l ++ (xspan l).map (· ^^^ a) := by
      simp [xspan,List.foldl_append]
    rw [c,h]
    exact ⟨_,rfl⟩

theorem cancel (x y a : ℕ) : (x ^^^ a) ^^^ (y ^^^ a) = x ^^^ y := by
  rw [Nat.xor_assoc,Nat.xor_comm a (y ^^^ a),Nat.xor_assoc y a a,
    Nat.xor_self,Nat.xor_zero]

theorem closed {x y : ℕ} {l : Labels} (hx : x ∈ xspan l) (hy : y ∈ xspan l) :
    x ^^^ y ∈ xspan l := by
  induction l using List.reverseRecOn generalizing x y with
  | nil =>
    simp [xspan] at hx hy
    rw [hx,hy,Nat.xor_self]
    exact hx ▸ (show x ∈ xspan [] from by simp [xspan,hx])
  | append_singleton l a ih =>
    rw [snoc] at hx hy ⊢
    rcases hx with hx|⟨x,hx,rfl⟩ <;> rcases hy with hy|⟨y,hy,rfl⟩
    · exact .inl (ih hx hy)
    · exact .inr ⟨_,ih hx hy,Nat.xor_assoc _ _ _⟩
    · refine .inr ⟨_,ih hx hy,?_⟩
      rw [Nat.xor_assoc,Nat.xor_comm y a,← Nat.xor_assoc]
    · rw [cancel]
      exact .inl (ih hx hy)

theorem parts {x : ℕ} {l r : Labels} (h : x ∈ xspan (l++r)) :
    ∃ a ∈ xspan l, ∃ b ∈ xspan r, a ^^^ b = x := by
  induction r using List.reverseRecOn generalizing x with
  | nil =>
    rw [List.append_nil] at h
    exact ⟨x,h,0,by simp [xspan],Nat.xor_zero x⟩
  | append_singleton r t ih =>
    rw [← List.append_assoc,snoc] at h
    rcases h with h|⟨y,hy,rfl⟩
    · obtain ⟨a,ha,b,hb,rfl⟩ := ih h
      exact ⟨a,ha,b,snoc.mpr (.inl hb),rfl⟩
    · obtain ⟨a,ha,b,hb,rfl⟩ := ih hy
      exact ⟨a,ha,_,snoc.mpr (.inr ⟨b,hb,rfl⟩),(Nat.xor_assoc a b t).symm⟩

def unsigned (c : Labels) := c.map (·%16384)
def sx (c : Labels) (x : ℕ) := c.map fun a => wt (x &&& clock a)%2
def sz (c : Labels) (z : ℕ) := c.map fun a => wt (shift a &&& z)%2

def check (c : Labels) (b : Labels) : Bool :=
  let m := stamp (xspan (unsigned c ++ b))
  let domain := List.range 128
  ((domain.map (sx c)).eraseDups).all fun s =>
    let xs := domain.filter (fun x => sx c x == s)
    let zs := domain.filter (fun z => sz c z == s)
    let a := xs.headD 0
    xs.all (fun x => m.testBit (x ^^^ a)) &&
      zs.all (fun z => m.testBit ((128*z) ^^^ a))

theorem halves (u : ℕ) : (u%128) ^^^ (128*(u/128)) = u := by
  have a : (u%128 ^^^ (128*(u/128)))%128 = u%128 := by
    rw [show 128 = 2^7 from rfl, Nat.xor_mod_two_pow]
    simp
  have b : (u%128 ^^^ (128*(u/128)))/128 = u/128 := by
    rw [show 128 = 2^7 from rfl, Nat.xor_div_two_pow]
    norm_num
  omega

theorem paired {c : Labels} {u : ℕ} (hu : u < 16384) (hc : ∀ a ∈ c, comm u a = true) :
    sx c (u%128) = sz c (u/128) := by
  unfold sx sz
  refine List.map_congr_left ?_
  intro a ha
  have d := hc a ha
  simp only [SevenSieve.comm,shift,clock,beq_iff_eq] at d ⊢
  rw [Nat.mod_eq_of_lt (show u/128 < 128 by omega)] at d
  omega

theorem covers {c b : Labels} {u : ℕ} (ok : check c b = true)
    (hu : u < 16384) (hc : ∀ a ∈ c, comm u a = true) :
    u ∈ xspan (unsigned c ++ b) := by
  have hx : u%128 ∈ List.range 128 := List.mem_range.mpr (by omega)
  have hz : u/128 ∈ List.range 128 := List.mem_range.mpr (by omega)
  have w := paired hu hc
  simp only [check,List.all_eq_true,List.mem_eraseDups,List.mem_filter,
    beq_iff_eq,Bool.and_eq_true,bit_iff] at ok
  have k := ok _ (List.mem_map_of_mem (f := sx c) hx)
  have p := closed (k.1 _ ⟨hx,rfl⟩) (k.2 _ ⟨hz,w.symm⟩)
  rw [cancel,halves] at p
  exact p

theorem represented_coset {c : Labels} {h : Hints} {u : ℕ}
    (ok : check c h.basis = true) (hu : u < 16384) (hc : ∀ a ∈ c, comm u a = true)
    (hi : u ∉ xspan (unsigned c)) :
    ∃ a ∈ xspan (unsigned c), ∃ v ∈ (xspan h.basis).drop 1, a ^^^ v = u ∧
      ∀ t ∈ signs v, extend (span c) t ∈ test3 c h := by
  obtain ⟨a,ha,v,hv,e⟩ := parts (covers ok hu hc)
  have hv' : v ∈ (xspan h.basis).drop 1 := by
    obtain ⟨l,p⟩ := span_zero h.basis
    rw [p,List.mem_cons] at hv
    rw [p,List.drop_succ_cons,List.drop_zero]
    rcases hv with rfl|k
    · rw [Nat.xor_zero] at e
      exact (hi (e ▸ ha)).elim
    · exact k
  exact ⟨a,ha,v,hv',e,fun t ht =>
    List.mem_flatMap.mpr ⟨v,hv',List.mem_map_of_mem ht⟩⟩

#print axioms represented_coset
end SevenSection
