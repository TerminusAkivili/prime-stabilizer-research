/- From the six character sums to a member of the very same sorted
core lists used by the terminal sieve, allowing repeated coverage. -/
import SevenSites
namespace SevenCoreReduction
open SevenBits SevenFlags SevenOdd SevenAxis SevenSites SevenSieve
set_option maxHeartbeats 3000000

theorem components {a : ℕ} (ha : a < 128) :
    shift (negWord 1 a) = a ∧ clock (negWord 1 a) = 0 ∧
    shift (negWord 128 a) = 0 ∧ clock (negWord 128 a) = a ∧
    shift (negWord 129 a) = a ∧ clock (negWord 129 a) = a := by
  have r : (16384+129*a) / 128 = 128+a := by omega
  unfold shift clock negWord
  rw [r]
  omega

theorem commute {g : Labels} (h : Group g) {a b c : ℕ}
    (ha : a < 128) (hb : b < 128) (hc : c < 128)
    (x : negWord 1 a ∈ g) (z : negWord 128 b ∈ g) (y : negWord 129 c ∈ g) :
    wt (a &&& b)%2 = 0 ∧ wt (a &&& c)%2 = 0 ∧ wt (b &&& c)%2 = 0 := by
  obtain ⟨ua,va,_⟩ := components ha
  obtain ⟨_,_,ub,vb,_⟩ := components hb
  obtain ⟨_,_,_,_,uc,vc⟩ := components hc
  have f := h.abelian _ x _ z
  have q := h.abelian _ x _ y
  have w := h.abelian _ z _ y
  simp only [SevenSieve.comm,ua,va,ub,vb,uc,vc,Nat.zero_and,Nat.and_zero,show wt 0 = 0 by decide,
    Nat.add_zero,Nat.zero_add,beq_iff_eq] at f q w
  rw [Nat.and_comm] at w
  exact ⟨f,q,w⟩

def selected (h : Labels) (a b c : ℕ) :=
  a < 128 ∧ b < 128 ∧ c < 128 ∧ negWord 1 a ∈ h ∧ negWord 128 b ∈ h ∧ negWord 129 c ∈ h

def coveredSeed (s : List ℕ) : Prop :=
  s ∈ sorted 7 0 8 ∧ (seed s ∈ cores 2 ∨ seed s ∈ cores 3)

theorem member {s : List ℕ} (hs : s ∈ sorted 7 0 8) (k : ℕ) (e : (seed s).length = k) :
    seed s ∈ cores k := by
  simp only [cores,List.mem_filter,beq_iff_eq]
  exact ⟨List.mem_map_of_mem hs,e⟩

theorem reduce {g : Labels} (h : Group g)
    (hx : vanish g 1) (hz : vanish g 128) (hy : vanish g 129) :
    ∃ a b c, selected g a b c ∧
      ∃ s, s.Perm (sites a b c) ∧ coveredSeed s := by
  obtain ⟨a,ha,na,ea,x⟩ := axis h (by decide : 1 ∈ axes) hx
  obtain ⟨b,hb,nb,eb,z⟩ := axis h (by decide : 128 ∈ axes) hz
  obtain ⟨c,hc,nc,ec,y⟩ := axis h (by decide : 129 ∈ axes) hy
  obtain ⟨fab,fac,fbc⟩ := commute h ha hb hc x z y
  let s := ordered (sites a b c)
  obtain ⟨p,t⟩ := perm_sorted a b c
  have k : s.Perm (sites a b c) := p
  have hs : s.length = 7 := by rw [k.length_eq]; simp [sites]
  refine ⟨a,b,c,⟨ha,hb,hc,x,z,y⟩,s,k,t,?_⟩
  obtain ⟨u,v,w⟩ := reconstruct _ _ _ ha hb hc
  have ra := (wt_perm hs k 0).trans (congrArg wt u)
  have rb := (wt_perm hs k 1).trans (congrArg wt v)
  have rc := (wt_perm hs k 2).trans (congrArg wt w)
  have ja : support s 0 ≠ 0 := by
    intro e; rw [e] at ra
    exact (wt_pos ha na).ne (by exact ra)
  have jb : support s 1 ≠ 0 := by
    intro e; rw [e] at rb
    exact (wt_pos hb nb).ne (by exact rb)
  have jc : support s 2 ≠ 0 := by
    intro e; rw [e] at rc
    exact (wt_pos hc nc).ne (by exact rc)
  have first : [support s 0,support s 1,support s 2].all
      (fun j => j != 0 && wt j % 2 == 0) = true := by
    simp [ja,jb,jc,ra,rb,rc,ea,eb,ec]
  have second :
      [support s 0 &&& support s 1,support s 0 &&& support s 2,
       support s 1 &&& support s 2].all (fun j => wt j % 2 == 0) = true := by
    simp only [List.all_cons,intersection hs k,u,v,w,fab,fac,fbc]
    rfl
  have same : support s 0 = support s 1 → support s 1 = support s 2 → wt (support s 0)%4 = 2 := by
    intro k₁ k₂
    have ab := equal_masks hs k _ _ k₁
    have bc := equal_masks hs k _ _ k₂
    rw [u,v] at ab
    rw [v,w] at bc
    subst c b
    rw [ra]
    apply consistent ha ea
    intro f
    have e := h.closed _ x _ z
    rw [f] at e
    exact h.signs _ e y
  by_cases eq : support s 0 = support s 1 ∧ support s 1 = support s 2
  · left
    apply member (s := s) t
    unfold seed
    dsimp only
    rw [first,second]
    simp [eq.1,eq.2,show wt (support s 2)%4 = 2 by rw [← eq.2,← eq.1]; exact same eq.1 eq.2]
  · right
    apply member (s := s) t
    unfold seed
    dsimp only
    rw [first,second]
    simp [eq]

#print axioms reduce
end SevenCoreReduction
