import Target

open scoped BigOperators

lemma PrefixBounds.sum_le_length_mul (values : List ℝ) (bound : ℝ)
    (hbound : ∀ value ∈ values, value ≤ bound) :
    values.sum ≤ (values.length : ℝ) * bound := by
  revert hbound
  induction values with
  | nil => simp
  | cons head tail inductionHypothesis =>
    intro hbound
    have hhead := hbound head (by simp)
    have htail := inductionHypothesis (fun value hvalue => hbound value (by simp [hvalue]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

lemma PrefixBounds.cross_sum (front back : List ℝ)
    (hcross : ∀ left ∈ front, ∀ right ∈ back, right ≤ left) :
    back.sum * (front.length : ℝ) ≤ front.sum * (back.length : ℝ) := by
  revert hcross
  induction front with
  | nil => simp
  | cons head tail inductionHypothesis =>
    intro hcross
    have hhead := PrefixBounds.sum_le_length_mul back head
      (fun value hvalue => hcross head (by simp) value hvalue)
    have htail := inductionHypothesis
      (fun left hleft right hright => hcross left (by simp [hleft]) right hright)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma PrefixBounds.prefix_average (values : List ℝ)
    (hdecreasing : values.Pairwise (fun left right => right ≤ left)) (count : ℕ) :
    values.sum * ((values.take count).length : ℝ) ≤
      (values.take count).sum * (values.length : ℝ) := by
  have hcross := PrefixBounds.cross_sum (values.take count) (values.drop count)
    (fun left hleft right hright =>
      hdecreasing.rel_of_mem_take_of_mem_drop hleft hright)
  have hsum : (values.take count).sum + (values.drop count).sum = values.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hlength : ((values.take count).length : ℝ) +
      ((values.drop count).length : ℝ) = (values.length : ℝ) := by
    have hlengthNat : (values.take count).length + (values.drop count).length =
        values.length := by
      rw [← List.length_append, List.take_append_drop]
    exact_mod_cast hlengthNat
  rw [← hsum, ← hlength]
  nlinarith only [hcross]

def PrefixBounds.spike (size : ℕ) (first rest : ℝ) : Fin size → ℝ :=
  fun index => if index.val = 0 then first else rest

lemma PrefixBounds.spike_sorted (size : ℕ) (first rest : ℝ) (horder : rest ≤ first) :
    Antitone (PrefixBounds.spike size first rest) := by
  intro left right hle
  by_cases hleft : left.val = 0
  · by_cases hright : right.val = 0 <;> simp [PrefixBounds.spike, hleft, hright, horder]
  · have hright : right.val ≠ 0 := by
      have hle' : left.val ≤ right.val := hle
      omega
    simp [PrefixBounds.spike, hleft, hright]

lemma PrefixBounds.spike_sum (size : ℕ) (hsize : 0 < size) (first rest : ℝ) :
    (∑ index, PrefixBounds.spike size first rest index) =
      first + ((size : ℝ) - 1) * rest := by
  cases size with
  | zero => omega
  | succ size =>
    simp [PrefixBounds.spike, Fin.sum_univ_succ, nsmul_eq_mul]

lemma PrefixBounds.spike_majorized (size : ℕ) (hsize : 1 < size)
    (first rest : ℝ) (hbalance : first + ((size : ℝ) - 1) * rest = 1)
    (values : Fin size → ℝ) (hdecreasing : Antitone values)
    (hsum : (∑ index, values index) = 1)
    (hfirst : first ≤ values ⟨0, by omega⟩) :
    AlvarezTensorBound.Majorizes values (PrefixBounds.spike size first rest) := by
  cases size with
  | zero => omega
  | succ size =>
    have hsizepos : (0 : ℝ) < size := by exact_mod_cast (by omega : 0 < size)
    have hbalance' : first + (size : ℝ) * rest = 1 := by
      simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hbalance
    have htailSorted : (List.ofFn (fun index : Fin size => values index.succ)).Pairwise
        (fun left right => right ≤ left) := by
      apply List.pairwise_ofFn.mpr
      intro left right hlt
      exact hdecreasing (by simpa using le_of_lt hlt)
    have htailSum : (List.ofFn (fun index : Fin size => values index.succ)).sum =
        1 - values 0 := by
      rw [List.sum_ofFn]
      rw [Fin.sum_univ_succ] at hsum
      linarith
    constructor
    · intro count hcount hcountSize
      cases count with
      | zero => omega
      | succ count =>
        have hcountSize' : count ≤ size := by omega
        have hcountReal : (count : ℝ) ≤ size := by exact_mod_cast hcountSize'
        have haverage := PrefixBounds.prefix_average
          (List.ofFn (fun index : Fin size => values index.succ)) htailSorted count
        rw [htailSum] at haverage
        simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hcountSize'] at haverage
        have hprefix : first + (count : ℝ) * rest ≤ values 0 +
            ((List.ofFn (fun index : Fin size => values index.succ)).take count).sum := by
          have hnonnegative : 0 ≤ ((size : ℝ) - count) * (values 0 - first) :=
            mul_nonneg (sub_nonneg.mpr hcountReal) (sub_nonneg.mpr hfirst)
          have hscaled := congrArg (fun value : ℝ => (count : ℝ) * value) hbalance'
          apply (mul_le_mul_iff_of_pos_left hsizepos).mp
          nlinarith only [haverage, hnonnegative, hscaled]
        simpa [List.ofFn_succ, PrefixBounds.spike, List.ofFn_const,
          List.take_replicate, Nat.min_eq_left hcountSize', nsmul_eq_mul] using hprefix
    · rw [List.sum_ofFn, List.sum_ofFn, hsum,
        PrefixBounds.spike_sum (size + 1) (by omega), hbalance]

lemma PrefixBounds.uniform_majorized (size : ℕ) (hsize : 0 < size)
    (values : Fin size → ℝ) (hdecreasing : Antitone values)
    (hsum : (∑ index, values index) = 1) :
    AlvarezTensorBound.Majorizes values (AlvarezTensorBound.uniform size) := by
  have hsorted : (List.ofFn values).Pairwise (fun left right => right ≤ left) :=
    List.pairwise_ofFn.mpr (fun _ _ hlt => hdecreasing (le_of_lt hlt))
  have hsizeReal : (0 : ℝ) < size := by exact_mod_cast hsize
  constructor
  · intro count hcount hcountSize
    have haverage := PrefixBounds.prefix_average (List.ofFn values) hsorted count
    simp only [List.sum_ofFn, hsum, one_mul, List.length_take, List.length_ofFn,
      Nat.min_eq_left hcountSize] at haverage
    have hquotient : (count : ℝ) / size ≤ ((List.ofFn values).take count).sum :=
      (div_le_iff₀ hsizeReal).mpr haverage
    simpa [AlvarezTensorBound.uniform, List.ofFn_const, List.take_replicate,
      Nat.min_eq_left hcountSize, nsmul_eq_mul, div_eq_mul_inv] using hquotient
  · simp [List.sum_ofFn, hsum, AlvarezTensorBound.uniform, nsmul_eq_mul,
      ne_of_gt hsizeReal]
