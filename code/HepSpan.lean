import HepSeeds
import SevenSection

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

open SevenSieve (comm span extend mul xspan signs)
open SevenSection (unsigned)

theorem xor14 (h : a<16384) (k : b<16384) : a ^^^ b<16384 :=
  Nat.xor_lt_two_pow (n:=14) h k

theorem unsigned_lt (h : a∈unsigned l) : a<16384 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Nat.mod_lt _ (by decide)

theorem x_lt (h : a∈xspan (unsigned l)) : a<16384 := by
  induction l using List.reverseRecOn generalizing a with
  | nil => simp [unsigned,xspan] at h;omega
  | append_singleton l i k =>
    rw [unsigned,List.map_append,List.map_singleton,SevenSection.snoc] at h
    rcases h with e|⟨u,e,rfl⟩
    · exact k e
    exact xor14 (k e) (Nat.mod_lt _ (by decide))

theorem Contains.extend (h : Contains s l) (e : Signed s a) :
    Contains s (SevenSieve.extend l a) := by
  intro b hb
  rcases List.mem_append.mp hb with k|k
  · exact h _ k
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp k
  exact (h _ u).product e

theorem Contains.span (h : Contains s l) : Contains s (SevenSieve.span l) := by
  induction l using List.reverseRecOn with
  | nil => simpa [Contains,SevenSieve.span] using Signed.zero s
  | append_singleton l a k =>
    have g := (k fun _ e => h _ (List.mem_append_left _ e)).extend (h a (by simp))
    simpa only [SevenSieve.span,List.foldl_append,List.foldl_cons,List.foldl_nil] using g

theorem mod_mul (e : comm a b=true) :
    mul a b%16384=(a%16384 ^^^ b%16384) := by
  rw [SevenAction.unsigned _ _ e]
  rw [show 16384=2^14 by rfl,Nat.xor_mod_two_pow]

theorem Contains.mods (h : Contains s l) (e : Signed s a) :
    unsigned (SevenSieve.extend l a)=unsigned l++(unsigned l).map (· ^^^ (a%16384)) := by
  simp only [unsigned,SevenSieve.extend,List.map_append,List.map_map]
  exact congrArg (_ ++ ·) (List.map_congr_left fun i hi => mod_mul ((h _ hi).commutes e))

theorem Contains.expand (h : Contains s l) :
    unsigned (SevenSieve.span l)=xspan (unsigned l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a k =>
    have c : Contains s l := fun _ e => h _ (List.mem_append_left _ e)
    have e : SevenSieve.span (l++[a])=SevenSieve.extend (SevenSieve.span l) a := by
      simp [SevenSieve.span]
    rw [e,c.span.mods (h _ (by simp)),k c]
    simp [unsigned,xspan]

theorem Contains.unsigned_mem (h : Contains s l) (e : a∈unsigned l) : lab a∈s.group := by
  obtain ⟨_,k,rfl⟩ := List.mem_map.mp e
  rw [show lab (_%16384)=lab _ from lab_eq.mpr (Nat.mod_mod _ _)]
  exact (h _ k).mem

theorem get_sign (z : a<16384) (p : lab a∈s.group) :
    ∃ w∈signs a,Signed s w ∧ w%16384=a := by
  rcases choose_sign (by omega : a<32768) p with h|h
  · exact ⟨a,by simp [signs],h,Nat.mod_eq_of_lt z⟩
  rcases neg_cases a (by omega) with ⟨_,k⟩|k
  · exact ⟨_,by simp [signs,k],h,by omega⟩
  omega

theorem fresh_extend (nd : l.Nodup) (k : ∀ i∈l,∀ j∈l,i ^^^ j≠a) :
    (l++l.map (· ^^^ a)).Nodup := by
  rw [List.nodup_append]
  refine ⟨nd,nd.map (fun i j e => ?_),?_⟩
  · simpa [Nat.xor_assoc] using congrArg (· ^^^ a) e
  intro i hi j p rfl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp p
  exact k _ hj _ hi (by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor])

theorem Fits.finish (h : Contains s l) (n : (unsigned l).Nodup)
    (e : (unsigned l).length=16) (t : Terminal s) : Fits s l :=
  fits_of (n.of_map _) h (by rw [unsigned,List.length_map] at e;exact e.trans t.symm)

end

end Heptad
#print axioms Heptad.Contains.expand
#print axioms Heptad.get_sign
#print axioms Heptad.fresh_extend
