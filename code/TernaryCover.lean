import TernaryRelation

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

theorem high_eq {b x y i : ℕ} (e : x/3^b=y/3^b) (h : b ≤ i) : tr x i=tr y i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [tr,pow_add,← Nat.div_div_eq_div_mul,e]

theorem high_inj {b x y : ℕ} (bl : b≤l) (hx : x<3^l) (hy : y<3^l)
    (h : ∀ i : Fin l,b ≤ i.val → tr x i.val=tr y i.val) : x/3^b=y/3^b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le bl
  rw [pow_add] at hx hy
  apply dig_inj (Nat.div_lt_of_lt_mul hx) (Nat.div_lt_of_lt_mul hy)
  funext i
  have z := h ⟨b+i.val,by omega⟩ (by simp)
  simpa only [tr,dig,pow_add,Nat.div_div_eq_div_mul] using z

theorem project {a : List ℕ} {b x y : ℕ}
    (e : a.length=l) (h : l≤12) (bl : b≤l) (g : allN b (fun i => atN a i<3^b)=true)
    (d : x/3^b=y/3^b) :
    mul l (a.map (wide l)) x / 3^b=mul l (a.map (wide l)) y / 3^b := by
  apply high_inj bl (small_lt _ _) (small_lt _ _)
  intro i hi
  change dig l (mul l _ x) i=dig l (mul l _ y) i
  rw [mix_matrix e h,mix_matrix e h,rowMap,rowMap,lin_apply,lin_apply,sum_apply,sum_apply]
  apply sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,dig]
  by_cases u : j.val<b
  · have q : atN a j < 3^i.val := lt_of_lt_of_le (of_decide_eq_true (allN_get g u))
      (Nat.pow_le_pow_right (by decide) hi)
    simp [tr,Nat.div_eq_of_lt q]
  · rw [high_eq d (le_of_not_gt u)]

def Covered (l : ℕ) (gs : List Sym) (es : List Edge) (x : ℕ) :=
  x=0 ∨ (∃ e ∈ es, e.x=x) ∨ ∃ g ∈ gs,mul l (g.g.map (wide l)) x<x

theorem cover_aux {gs : List Sym} {es : List Edge} {x b : ℕ} {c : Cover}
    (h : coverOK l gs es x b c=true) (hl : l≤12) (bl : b≤l)
    (eg : ∀ g ∈ gs,g.g.length=l) (hx : 3^b ∣ x)
    {y : ℕ} (lo : x≤y) (hi : y<x+3^b) : Covered l gs es y := by
  induction c generalizing b x with
  | hit =>
    rw [coverOK] at h
    obtain ⟨t,u⟩ := andB h
    have z : b=0 := eq_of_beq t
    subst b
    have w : y=x := by simp at hi;omega
    subst y
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_map] at u
    exact u.imp_right Or.inl
  | cut j =>
    rw [coverOK] at h
    cases t : gs[j]? with
    | none => simp [t] at h
    | some g =>
      rw [t] at h
      obtain ⟨m,q⟩ := andB h
      have mem : g∈gs := List.mem_of_getElem? t
      refine Or.inr (Or.inr ⟨g,mem,?_⟩)
      obtain ⟨z,rfl⟩ := hx
      have pos : 0<3^b := by positivity
      have eq : y/3^b=(3^b*z)/3^b := by
        rw [Nat.mul_div_cancel_left _ pos]
        exact Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rw [mul_comm,Nat.mul_succ];exact hi)
      have v := project (eg g mem) hl bl m eq
      apply Nat.lt_of_div_lt_div
      rw [v,eq]
      exact of_decide_eq_true q
  | fork c₀ c₁ c₂ i₀ i₁ i₂ =>
    cases b with
    | zero => simp [coverOK] at h
    | succ b =>
      rw [coverOK] at h
      obtain ⟨z,w⟩ := andB h
      obtain ⟨u,v⟩ := andB z
      rw [pow_succ] at hi hx
      have a := dvd_trans (dvd_mul_right (3^b) 3) hx
      by_cases j : y < x+3^b
      · exact i₀ u (by omega) a lo j
      by_cases k : y < x+2*3^b
      · exact i₁ v (by omega) (dvd_add a (dvd_refl _)) (by omega) (by omega)
      exact i₂ w (by omega) (dvd_add a (dvd_mul_left _ _)) (by omega) (by omega)

theorem coverage {gs : List Sym} {es : List Edge} {c : Cover}
    (h : coverOK l gs es 0 l c=true) (hl : l≤12)
    (eg : ∀ g ∈ gs,g.g.length=l) (x : W l) (hx : x≠0) :
    (∃ e ∈ es, dig l e.x=x) ∨ ∃ g ∈ gs,code (rowMap g.g x)<code x := by
  have a := cover_aux h hl (le_refl _) eg (dvd_zero _) (Nat.zero_le (code x)) (by simpa using code_lt x)
  rcases a with z | ⟨e,he,b⟩ | ⟨g,hg,d⟩
  · exact False.elim (hx (by rw [← dig_code x,z,dig_zero]))
  · exact .inl ⟨e,he,by rw [b,dig_code]⟩
  · refine .inr ⟨g,hg,?_⟩
    rw [← dig_code x,← mix_matrix (eg g hg) hl,mul,code_dig (small_lt _ _),dig_code]
    exact d

end

end Ternary
#print axioms Ternary.coverage
