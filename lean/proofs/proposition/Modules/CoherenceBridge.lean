import Target
import D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound

open scoped BigOperators ComplexOrder
open Matrix

lemma CoherenceBridge.upper_bound {dimension : ℕ}
    (state : Matrix (Fin dimension) (Fin dimension) ℂ) (coherence : Fin dimension → ℝ)
    (hcoherence : AlvarezTensorBound.IsCoherenceVector state coherence) :
    D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.IsMajorizationUpperBound
      state coherence := by
  refine ⟨hcoherence.1.1.1, hcoherence.1.1.2.1, hcoherence.1.1.2.2, ?_⟩
  intro values hvalues
  have hvalues' : values ∈ AlvarezTensorBound.coherenceSet state := by
    simpa only [AlvarezTensorBound.coherenceSet, AlvarezTensorBound.IsDecomposition,
      AlvarezTensorBound.decreasingRearrangement,
      D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.coherenceSet,
      D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.decreasingRearrangement,
      D5.S3.Quantum.Information.CoherenceAssistanceRoofEquality.IsDecomposition,
      D5.S3.Quantum.Information.CoherenceAssistanceRoofEquality.coherenceVector,
      D5.S3.Quantum.PureState.PureStateHandshake.rankOneDensity] using hvalues
  have hmajorization := hcoherence.1.2 values hvalues'
  simpa only [AlvarezTensorBound.Majorizes, AlvarezTensorBound.decreasingRearrangement,
    D5.S3.Quantum.Matrix.LinDTIMajorizationRefutation.Majorizes,
    D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.decreasingRearrangement,
    List.length_ofFn] using hmajorization

lemma CoherenceBridge.rearrangement_sum {size : ℕ} (values : Fin size → ℝ) :
    (∑ index, AlvarezTensorBound.decreasingRearrangement values index) =
      ∑ index, values index := by
  exact Equiv.sum_comp (Tuple.sort (α := ℝᵒᵈ) values) values

lemma CoherenceBridge.rearrangement_sorted {size : ℕ} (values : Fin size → ℝ) :
    Antitone (AlvarezTensorBound.decreasingRearrangement values) := by
  exact Tuple.monotone_sort (α := ℝᵒᵈ) values

lemma CoherenceBridge.rearrangement_max {size : ℕ} (hsize : 0 < size)
    (values : Fin size → ℝ) (index : Fin size) :
    values index ≤ AlvarezTensorBound.decreasingRearrangement values ⟨0, hsize⟩ := by
  have hmaximum := Tuple.monotone_sort (α := ℝᵒᵈ) values
    (show (⟨0, hsize⟩ : Fin size) ≤ (Tuple.sort (α := ℝᵒᵈ) values).symm index from
      Nat.zero_le _)
  change values ((Tuple.sort (α := ℝᵒᵈ) values)
    ((Tuple.sort (α := ℝᵒᵈ) values).symm index)) ≤ _ at hmaximum
  simpa only [Equiv.apply_symm_apply] using hmaximum

lemma CoherenceBridge.spectrum_sum {dimension : ℕ}
    {state : Matrix (Fin dimension) (Fin dimension) ℂ}
    (hstate : state.IsHermitian) (htrace : state.trace = 1) :
    (∑ index, AlvarezTensorBound.sortedSpectrum hstate index) = 1 := by
  rw [AlvarezTensorBound.sortedSpectrum, CoherenceBridge.rearrangement_sum]
  have htrace' := congrArg Complex.re hstate.trace_eq_sum_eigenvalues
  rw [htrace] at htrace'
  simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using htrace'.symm

lemma CoherenceBridge.tensor_sum {dimension : ℕ} (left right : Fin dimension → ℝ) :
    (∑ index, AlvarezTensorBound.sortedTensor left right index) =
      (∑ index, left index) * ∑ index, right index := by
  rw [AlvarezTensorBound.sortedTensor, CoherenceBridge.rearrangement_sum]
  calc
    _ = ∑ pair : Fin dimension × Fin dimension, left pair.1 * right pair.2 := by
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp (finProdFinEquiv :
          Fin dimension × Fin dimension ≃ Fin (dimension * dimension))
          (fun index =>
            let pair := (finProdFinEquiv :
              Fin dimension × Fin dimension ≃ Fin (dimension * dimension)).symm index
            left pair.1 * right pair.2)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]

lemma CoherenceBridge.tensor_first {dimension : ℕ} (hdimension : 1 ≤ dimension)
    (state : Matrix (Fin dimension) (Fin dimension) ℂ) (hstate : state.PosSemidef)
    (htrace : state.trace = 1) (coherence : Fin dimension → ℝ)
    (hcoherence : AlvarezTensorBound.IsCoherenceVector state coherence) :
    1 / (dimension : ℝ) ≤
      AlvarezTensorBound.sortedTensor coherence
        (AlvarezTensorBound.sortedSpectrum hstate.isHermitian)
        ⟨0, by nlinarith⟩ := by
  classical
  letI : Nonempty (Fin dimension) := ⟨⟨0, hdimension⟩⟩
  obtain ⟨index, hindex⟩ : ∃ index, hstate.isHermitian.eigenvalues index =
      D5.S3.Quantum.Measurement.AdvantageQuantumNonSimulability.aqGreatestEigenvalue
        hstate.isHermitian :=
    (Set.range_nonempty hstate.isHermitian.eigenvalues).csSup_mem (Set.finite_range _)
  let sortedIndex := (Tuple.sort (α := ℝᵒᵈ) hstate.isHermitian.eigenvalues).symm index
  have hspectrum : AlvarezTensorBound.sortedSpectrum hstate.isHermitian sortedIndex =
      D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.maxEigenvalue state := by
    simp only [AlvarezTensorBound.sortedSpectrum,
      AlvarezTensorBound.decreasingRearrangement, Function.comp_apply, sortedIndex,
      Equiv.apply_symm_apply,
      D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.maxEigenvalue,
      dif_pos hstate.isHermitian, hindex]
  have hmaximum := CoherenceBridge.rearrangement_max
    (show 0 < dimension * dimension by nlinarith)
    (fun index : Fin (dimension * dimension) =>
      let pair := (finProdFinEquiv :
        Fin dimension × Fin dimension ≃ Fin (dimension * dimension)).symm index
      coherence pair.1 * AlvarezTensorBound.sortedSpectrum hstate.isHermitian pair.2)
    (finProdFinEquiv (⟨0, hdimension⟩, sortedIndex))
  have hproduct :=
    D5.S3.Quantum.Information.CoherenceVectorSpectrumProductBound.result dimension
      hdimension state ⟨hstate, htrace⟩ coherence
      (CoherenceBridge.upper_bound state coherence hcoherence)
  apply hproduct.trans
  simpa only [Equiv.symm_apply_apply, hspectrum, AlvarezTensorBound.sortedTensor] using hmaximum
