import HepRows

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {π τ : Perm}
open SevenSieve (comm span extend mul xspan signs cores sixCore)
open SevenSection (unsigned)
open SevenFlags (clock)
open SevenColumns (cases7 matrices row transform)
variable {e t' : ℕ}
open SevenSieve (support label)
open SevenPairAll (first second)

def package5 (l : Labels) (a : ℕ) := 16::(l.map (·+16)++[a])
def combined (a b i : ℕ) := col a b i+16*bit 63 i

theorem combined_eq (h : Pair s a b) :
    List.ofFn (fun i : Fin 7 => combined a b i)=package5 (row5 a b) (col a b 6) := by
  have g : col a b 0=0 := by rw [col,h.1.2,h.2.1.2]
  change (col a b 0+16)::((row5 a b).map (·+16)++[col a b 6])=_
  rw [g];rfl

theorem combined_bits (a b i : ℕ) :
    bit (combined a b i) 0=bit (sh a) i ∧ bit (combined a b i) 1=bit (clock a) i ∧
    bit (combined a b i) 2=bit (sh b) i ∧ bit (combined a b i) 3=bit (clock b) i ∧
    bit (combined a b i) 4=bit 63 i := by
  norm_num [combined,col,digit,bit]
  omega

theorem support_eq {a j : ℕ} {f : Fin 7 → ℕ} (h : a<128)
    (k : ∀ i : Fin 7,bit (f i) j=bit a i) : support (List.ofFn f) j=a := by
  apply bin_inj (n:=7) (SevenSites.size List.length_ofFn _) h
  funext i;rw [bin,bin,column,k]

theorem packaged (h : Pair s a b) :
    let l := package5 (row5 a b) (col a b 6)
    support l 0=sh a ∧ support l 1=clock a ∧ support l 2=sh b ∧
    support l 3=clock b ∧ support l 4=63 := by
  dsimp only;rw [← combined_eq h]
  have x (w : ℕ) : sh w<128 := Nat.mod_lt _ (by decide)
  have z (w : ℕ) : clock w<128 := Nat.mod_lt _ (by decide)
  exact ⟨support_eq (x _) (fun i => (combined_bits _ _ i).1),
    support_eq (z _) (fun i => (combined_bits _ _ i).2.1),
    support_eq (x _) (fun i => (combined_bits _ _ i).2.2.1),
    support_eq (z _) (fun i => (combined_bits _ _ i).2.2.2.1),
    support_eq (by decide) (fun i => (combined_bits _ _ i).2.2.2.2)⟩

theorem packed_values (ha : a<16) (hb : b<16) (hc : c<16) (hd : d<16) (he : e<16)
    (ht : t'<16) :
    let l := package5 [a,b,c,d,e] t'
    support l 0 + 128*support l 1 = first a b c d e t' ∧
    support l 2 + 128*support l 3 = second a b c d e t' ∧ support l 4=63 := by
  have bits (x : ℕ) : bit (x+16) 0=x%2 ∧ bit (x+16) 1=x/2%2 ∧
      bit (x+16) 2=x/4%2 ∧ bit (x+16) 3=x/4/2%2 := by
    norm_num [bit,Nat.div_div_eq_div_mul];omega
  have high (x : ℕ) (h : x<16) : bit (x+16) 4=1 := by norm_num [bit];omega
  simp only [package5,support,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.foldr_cons,List.foldr_nil,(bits _).1,(bits _).2.1,(bits _).2.2.1,(bits _).2.2.2,
    high _ ha,high _ hb,high _ hc,high _ hd,high _ he]
  norm_num [first,second,label,SevenSieve.letter,bit,Nat.div_div_eq_div_mul]
  omega

theorem place_low (π : Perm) (h : a<16384) :
    place π a=pin π (sh a)+128*pin π (clock a) ∧ place π a<16384 := by
  have e := (place_fields π a).2.2
  exact ⟨by rw [place,Nat.div_eq_of_lt h,mul_zero,add_zero],by omega⟩

theorem present_pair (h : Pair s u v) (k : (row5 u v).Perm [a,b,c,d,e])
    (ha : a<16) (hb : b<16) (hc : c<16) (hd : d<16) (he : e<16) :
    ∃ π,pin π 63=63 ∧ place π u=first a b c d e (col u v 6) ∧
      place π v=second a b c d e (col u v 6) := by
  let r := col u v 6
  have f : (package5 (row5 u v) r).Perm (package5 [a,b,c,d,e] r) :=
    List.Perm.cons _ ((k.map _).append_right _)
  obtain ⟨π,p⟩ := sort_columns (by rfl) f
  obtain ⟨l,m,x,y,z⟩ := packaged h
  obtain ⟨o,w,j⟩ := packed_values ha hb hc hd he (col_lt u v 6)
  exact ⟨π,by exact (congrArg (pin π) z.symm).trans ((p 4).trans j),by rw [(place_low π h.1.1.1).1,← l,← m,p,p,o],
    by rw [(place_low π h.2.1.1.1).1,← x,← y,p,p,w]⟩

end

end Heptad
#print axioms Heptad.packaged
#print axioms Heptad.packed_values
#print axioms Heptad.present_pair
