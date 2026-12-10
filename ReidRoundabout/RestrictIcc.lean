/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.DeltaIntegral

/-!
# Rd-continuous extension to a restricted time scale

A copy of a lemma that is private in `TimeScales/DeltaIntegral.lean`: a function that is pointwise
rd-continuous on `T ∩ [a, b)`, with a left limit at `b` when `b` is left-dense, agrees on
`T ∩ [a, b)` with a function that is rd-continuous on the time scale `T ∩ [a, b]`.
-/

@[expose] public section

open Set Filter Topology

namespace ReidRoundabout

variable {E : Type*} [NormedAddCommGroup E]

/-- A function that is pointwise rd-continuous on `T ∩ [a, b)` with a left limit at `b` (when `b`
is left-dense) agrees on `T ∩ [a, b)` with a function that is globally rd-continuous on the
restricted time scale `T ∩ [a, b]`. -/
theorem exists_isRdContinuous_restrictIcc (T : TimeScale) {f : ℝ → E} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hf : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.IsRdContinuousAt f t)
    (hf_left : T.IsLeftDense b → ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Iio b] b) (𝓝 l)) :
    ∃ g : ℝ → E, (T.restrictIcc ha hab).IsRdContinuous g ∧
      ∀ t ∈ (T : Set ℝ) ∩ Ico a b, g t = f t := by
  classical
  let T' := T.restrictIcc ha hab
  let g : ℝ → E := fun x ↦
    if x = b then
      if h : T.IsLeftDense b then (hf_left h).choose else f b
    else f x
  have hg_eq : ∀ t, t < b → g t = f t := fun t htb ↦ by simp [g, ne_of_lt htb]
  have hld_sub : ∀ {t : ℝ}, T'.IsLeftDense t → T.IsLeftDense t := by
    intro t hld'
    rw [T.isLeftDense_iff hld'.mem.1]
    intro ε hε
    obtain ⟨s, hs', h1, h2⟩ := (T'.isLeftDense_iff hld'.mem).mp hld' ε hε
    exact ⟨s, hs'.1, h1, h2⟩
  refine ⟨g, ⟨?_, ?_⟩, fun t ht ↦ hg_eq t ht.2.2⟩
  · intro t ht hσ'
    rcases eq_or_lt_of_le ht.2.2 with rfl | htb
    · by_cases hld' : T'.IsLeftDense t
      · have hld : T.IsLeftDense t := hld_sub hld'
        set L := (hf_left hld).choose
        have hL : Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 L) := (hf_left hld).choose_spec
        have hgt : g t = L := by simp [g, hld, L]
        rw [Metric.continuousWithinAt_iff, hgt]
        intro ε hε
        have hev := (Metric.tendsto_nhds.mp hL) ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun s hs' hsdist ↦ ?_⟩
        rcases eq_or_lt_of_le hs'.2.2 with rfl | hst
        · simpa [hgt] using hε
        · rw [hg_eq s hst]
          exact hball hsdist ⟨hs'.1, hst⟩
      · have hnotrd' : ¬T'.IsRightDense t := fun hrd' ↦ by
          obtain ⟨s, hs', hts⟩ := hrd'.exists_gt
          exact not_lt_of_ge hs'.2.2 hts
        have hev : ∀ᶠ s in 𝓝[(T' : Set ℝ)] t, s = t := by
          filter_upwards [T'.eventually_le_of_not_isRightDense ht hnotrd',
            T'.eventually_ge_of_not_isLeftDense ht hld'] with s h1 h2
          exact le_antisymm h1 h2
        exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
    · have hσ : T.σ t = t := by
        rw [← T.sigma_restrictIcc_eq ha hb hab ⟨ht.1, ht.2.1, htb⟩, hσ']
      have hcont : ContinuousWithinAt f (T' : Set ℝ) t :=
        ((hf t ⟨ht.1, ht.2.1, htb⟩).continuousWithinAt_of_sigma_eq hσ).mono (fun _ h ↦ h.1)
      refine hcont.congr_of_eventuallyEq ?_ (hg_eq t htb)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb)] with s hsb
      exact hg_eq s hsb
  · intro t hld'
    have hld : T.IsLeftDense t := hld_sub hld'
    have hsub : (T' : Set ℝ) ∩ Iio t ⊆ (T : Set ℝ) ∩ Iio t :=
      Set.inter_subset_inter_left _ (fun _ h ↦ h.1)
    rcases eq_or_lt_of_le hld'.mem.2.2 with rfl | htb
    · obtain ⟨L, hL⟩ := hf_left hld
      refine ⟨L, (hL.mono_left (nhdsWithin_mono t hsub)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hg_eq s hs.2).symm
    · obtain ⟨L, hL⟩ := (hf t ⟨hld'.mem.1, hld'.mem.2.1, htb⟩).exists_left_limit hld
      refine ⟨L, (hL.mono_left (nhdsWithin_mono t hsub)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hg_eq s (hs.2.trans htb)).symm

end ReidRoundabout
