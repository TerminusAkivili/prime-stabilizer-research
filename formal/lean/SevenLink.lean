/- Common interface for sorting the cores and certifying each trial.
The interpretation of an arbitrary physical circuit and the transport
into the stated coordinates remain separate hypotheses. -/
import SevenAction
import SevenComplete

namespace SevenLink
open SevenBits SevenFlags SevenSieve SevenLinear SevenUniversal SevenMatrix SevenAction SevenLogical
open SevenDecoderTest SevenGame SevenPairs SevenCover Complex
noncomputable section

structure Decoded (g : Labels) (c : Coeff) : Prop where
  bits : ∀ x ∈ g, x < 32768
  universal_output : universal c
  preserves_input : preserves c
  iso : SevenMatrix.isometry g c
  pauli : ∀ q, logical g q → ∃ p s : ℕ, 0 < p ∧ p < 64 ∧
    ∀ j < 8, measured g q j j =
      16 * ((pm s : ℂ) * I ^ orderY p) * amplitude (dicke c j) p
  nonzero : ∃ a b : ℂ, (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0

theorem spectrum {g : Labels} {c : Coeff} (t : Decoded g c) : SevenCover.necessary g := by
  have d : clifford g c := by
    intro q hq
    obtain ⟨p,s,hp,hu,k⟩ := t.pauli q hq
    exact ⟨p,s,hp,hu,fun j hj => (reading hq j j).trans (k j hj)⟩
  obtain ⟨a,b,u⟩ := t.nonzero
  exact SevenDecoderTest.necessary t.universal_output t.preserves_input t.bits t.iso d u

theorem core {g : Labels} {c : Coeff} (t : Decoded g c)
    (group : SevenAxis.Group g) (six : SevenNecessary.decodes g c) :
    ∃ x z y, SevenCoreReduction.selected g x z y ∧
      ∃ s, s.Perm (SevenSites.sites x z y) ∧ SevenCoreReduction.coveredSeed s := by
  obtain ⟨a,b,u⟩ := t.nonzero
  exact (SevenNecessary.projection_to_core group t.bits t.universal_output
    t.preserves_input six (matrix t.bits t.iso) u).2.2

def certified (g : Labels) : Prop :=
  ∃ a ∈ SevenFlagData.groups, ∃ p, permOK p = true ∧
    (∀ u ∈ a, relabel p u ∈ g) ∧ SevenFlags.chart a = true ∧
    SevenFlags.gram a = potential SevenFlagData.table (key (tokens a) full 0) ∧
    (fixedForm SevenFlagData.table (tokens a)).below (.scalar 32) = true ∧
    adaptiveCheck SevenFlagData.table (tokens a) = true

theorem rank_three (s : Labels) (hs : s ∈ cores 3) :
    ∃ h, sectionOK s h = true ∧ ∀ g ∈ test3 s h, ∀ c, Decoded g c → certified g := by
  obtain ⟨h,k,t⟩ := SevenComplete.rank_three s hs
  exact ⟨h,k,fun g hg _ d => SevenComplete.validated (t g hg (spectrum d))⟩

theorem rank_two (q : ℕ × ℕ) (hq : q ∈ indices) :
    ∀ g ∈ trials q.1 q.2, ∀ c, Decoded g c → certified g :=
  fun g hg _ d => SevenComplete.validated (SevenComplete.rank_two q hq g hg (spectrum d))

#print axioms core
#print axioms rank_three
#print axioms rank_two
end
end SevenLink
