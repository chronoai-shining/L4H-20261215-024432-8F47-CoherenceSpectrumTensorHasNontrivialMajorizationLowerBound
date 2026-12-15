-- trureturing-ref: 4e9d72cabef7f13c156d08795a3889fe9439ccd3
import Target
import PrefixBounds
import CoherenceBridge

open scoped BigOperators ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  intro dimension hdimension
  have hdimensionReal : (2 : ℝ) ≤ dimension := by exact_mod_cast hdimension
  have hdimensionPositive : (0 : ℝ) < dimension := by linarith
  have hdimensionNext : (0 : ℝ) < (dimension : ℝ) + 1 := by linarith
  have hsize : 1 < dimension * dimension := by nlinarith
  let first : ℝ := 1 / dimension
  let rest : ℝ := 1 / ((dimension : ℝ) * ((dimension : ℝ) + 1))
  let bound := PrefixBounds.spike (dimension * dimension) first rest
  have hbalance : first + (((dimension * dimension : ℕ) : ℝ) - 1) * rest = 1 := by
    dsimp [first, rest]
    push_cast
    field_simp [ne_of_gt hdimensionPositive, ne_of_gt hdimensionNext]
    <;> ring
  have horder : rest ≤ first := by
    dsimp [first, rest]
    apply div_le_div_of_nonneg_left (by norm_num) hdimensionPositive
    nlinarith
  have hsorted : Antitone bound := PrefixBounds.spike_sorted _ _ _ horder
  have hsum : (∑ index, bound index) = 1 := by
    rw [PrefixBounds.spike_sum _ (by omega)]
    exact hbalance
  refine ⟨bound, ⟨hsorted, ?_, hsum⟩,
    PrefixBounds.uniform_majorized _ (by omega) bound hsorted hsum, ?_, ?_⟩
  · intro index
    dsimp [bound, PrefixBounds.spike]
    split <;> dsimp [first, rest] <;> positivity
  · intro hequal
    have hfirst := congrFun hequal (⟨0, by omega⟩ : Fin (dimension * dimension))
    have hsame : (1 : ℝ) / dimension = 1 / ((dimension : ℝ) * dimension) := by
      simpa [bound, PrefixBounds.spike, first, AlvarezTensorBound.uniform] using hfirst
    have hnonzero : (dimension : ℝ) ≠ 0 := ne_of_gt hdimensionPositive
    field_simp [hnonzero] at hsame
    nlinarith
  · intro state hstate htrace coherence hcoherence
    apply PrefixBounds.spike_majorized _ hsize first rest hbalance
      (AlvarezTensorBound.sortedTensor coherence
        (AlvarezTensorBound.sortedSpectrum hstate.isHermitian))
    · exact CoherenceBridge.rearrangement_sorted _
    · rw [CoherenceBridge.tensor_sum, hcoherence.1.1.2.2,
        CoherenceBridge.spectrum_sum hstate.isHermitian htrace, mul_one]
    · exact CoherenceBridge.tensor_first (by omega) state hstate htrace coherence hcoherence
