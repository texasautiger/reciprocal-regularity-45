import TimeScales.SelfAdjoint.Existence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Two independent obstructions to the global IVP in Bohner and Peterson, Theorem 4.5.
The time scale is unbounded above, so both derivative domains are the entire scale. -/
open Set Filter Topology
namespace TimeScale.SelfAdjoint.Counterexamples45
noncomputable section

def T : TimeScale where
  carrier := Icc (-1) 0 ∪ Ici 1
  isClosed' := isClosed_Icc.union isClosed_Ici
  nonempty' := ⟨0, Or.inl ⟨by norm_num, le_rfl⟩⟩

abbrev a : ℝ := -(1/2)
private theorem a_mem : a ∈ T := Or.inl ⟨by norm_num, by norm_num⟩
private theorem zero_mem : (0:ℝ) ∈ T := Or.inl ⟨by norm_num, le_rfl⟩
private theorem memκ {t : ℝ} (ht : t ∈ T) : t ∈ T.kappa :=
  T.mem_kappa_of_lt ht (s := max 1 t + 1)
    (Or.inr (by change 1 ≤ max 1 t + 1; linarith [le_max_left (1:ℝ) t]))
    (by linarith [le_max_right (1:ℝ) t])

private theorem memκ₂ {t : ℝ} (ht : t ∈ T) : t ∈ T.kappa2 :=
  ⟨memκ ht, memκ (T.sigma_mem ht)⟩

private theorem sigma_zero : T.σ 0 = 1 := by
  have h1 : (1:ℝ) ∈ T := Or.inr (show (1:ℝ) ≤ 1 from le_rfl)
  apply le_antisymm (T.sigma_le_of_lt h1 zero_lt_one)
  rw [T.sigma_eq_sInf ⟨1,h1,zero_lt_one⟩]
  apply le_csInf (s := {s : ℝ | s ∈ T ∧ 0 < s}) ⟨1,h1,zero_lt_one⟩
  rintro t ⟨ht,h⟩
  rcases (show t ∈ Icc (-1:ℝ) 0 ∪ Ici 1 from ht) with hl | hr
  · linarith [hl.2]
  · exact hr

private theorem sigma_left {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 0) : T.σ s = s := by
  apply le_antisymm _ (T.le_sigma _)
  by_contra! h
  obtain ⟨r,h1,h2⟩ := exists_between (lt_min hs.2 h)
  have hr : r ∈ T := Or.inl ⟨hs.1.le.trans h1.le,(h2.trans_le (min_le_left _ _)).le⟩
  exact T.not_mem_of_lt_of_lt_sigma h1 (h2.trans_le (min_le_right _ _)) hr

/-- Glue continuous real functions at the right-scattered point zero. -/
private theorem rd_cut {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    T.IsRdContinuous (fun t ↦ if t < 0 then g t else h t) := by
  let F := fun t ↦ if t < 0 then g t else h t
  have away {t : ℝ} (ht : t ≠ 0) : ContinuousAt F t := by
    rcases lt_or_gt_of_ne ht with hl | hr
    · apply hg.continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hl] with s hs
      simp [F,show s < 0 from hs]
    · apply hh.continuousAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [F,not_lt.mpr (show 0 < s from hs).le]
  constructor
  · intro t _ hσ
    exact (away (by rintro rfl; rw [sigma_zero] at hσ; norm_num at hσ)).continuousWithinAt
  · intro t _
    by_cases ht : t = 0
    · subst t
      refine ⟨g 0, (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [show s < 0 from hs.2]
    · exact ⟨F t, (away ht).tendsto.mono_left nhdsWithin_le_nhds⟩

def p₁ (t : ℝ) := if t < 0 then -t else 1
def p₂ (t : ℝ) : ℝ := if t < 0 then 1 else 2

/-- Chapter 4 coefficient assumptions and the forcing assumption of Theorem 4.5. -/
def PrintedHyp (p q f : ℝ → ℝ) : Prop :=
  T.IsRdContinuous p ∧ (∀ t ∈ T, p t ≠ 0) ∧ T.IsRdContinuous q ∧ T.IsRdContinuous f

theorem first_hyp : PrintedHyp p₁ 0 0 := by
  refine ⟨rd_cut continuous_neg continuous_const, ?_, T.isRdContinuous_const 0, T.isRdContinuous_const 0⟩
  intro t _
  unfold p₁
  split <;> linarith

theorem second_hyp : PrintedHyp p₂ 0 0 := by
  refine ⟨rd_cut continuous_const continuous_const, ?_, T.isRdContinuous_const 0, T.isRdContinuous_const 0⟩
  intro t _
  unfold p₂
  split <;> norm_num

theorem second_corrected_hyp : SelfAdjointHyp T p₂ 0 := by
  refine ⟨second_hyp.1, second_hyp.2.2.1, second_hyp.2.1, ?_⟩
  convert rd_cut (g := fun _ ↦ (1:ℝ)⁻¹) (h := fun _ ↦ (2:ℝ)⁻¹) continuous_const continuous_const using 1
  funext t
  by_cases ht : t < 0 <;> simp [p₂,ht]

/-- Printed domain and equation. The rd-continuous extension expresses rd-continuity
of the second expression on its derivative domain, which here equals T. -/
structure BookSolution (p q f x : ℝ → ℝ) : Prop where
  diff : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt x t
  cont : ContinuousOn (T.deltaDeriv x) T.kappa
  fluxDiff : ∀ t ∈ T.kappa2, T.DeltaDifferentiableAt (quasiDeriv T p x) t
  fluxRd : ∃ g : ℝ → ℝ, T.IsRdContinuous g ∧
    ∀ t ∈ T.kappa2, T.deltaDeriv (quasiDeriv T p x) t = g t
  equation : ∀ t ∈ T.kappa2, L T p q x t = f t

theorem BookSolution.toAFTS {p q f x} (h : BookSolution p q f x) : IsSolution T p q f x := by
  refine ⟨⟨h.diff, ?_, h.fluxDiff, h.fluxRd⟩, h.equation⟩
  intro t ht
  have hm := T.kappa_subset ht
  exact ((h.fluxDiff t (memκ₂ hm)).hasDeltaDerivAt.continuousWithinAt hm).mono T.kappa_subset

private theorem flux_constant {p x : ℝ → ℝ} (hx : IsSolution T p 0 0 x) {s : ℝ} (hs : s ∈ T) :
    p s * T.deltaDeriv x s = p a * T.deltaDeriv x a := by
  apply T.eq_of_hasDeltaDerivAt_zero (f := quasiDeriv T p x) hs a_mem
  intro t ht
  have hk := memκ₂ (T.kappa_subset ht)
  have hz : T.deltaDeriv (quasiDeriv T p x) t = 0 := by simpa [L] using hx.2 t hk
  exact hz ▸ (hx.1.deltaDifferentiableAt_quasiDeriv t hk).hasDeltaDerivAt

private theorem seg {t : ℝ} (ht : t ∈ Icc a 0) : t ∈ T :=
  Or.inl ⟨le_trans (by norm_num : (-1:ℝ) ≤ a) ht.1, ht.2⟩

/-- Even the quasi-derivative domain cannot accommodate this initial velocity. -/
theorem first_no_afts : ¬ ∃ x, IsSolution T p₁ 0 0 x ∧ x a = 0 ∧ T.deltaDeriv x a = 2 := by
  rintro ⟨x,hx,h0,hv⟩
  let F := fun t : ℝ ↦ t * Real.exp (x t)
  have hc : ContinuousOn F (Icc a 0) := by
    intro t ht
    apply continuousWithinAt_id.mul
    apply Real.continuous_exp.continuousAt.comp_continuousWithinAt
    exact
      (((hx.1.deltaDifferentiableAt t (memκ (seg ht))).hasDeltaDerivAt.continuousWithinAt
        (seg ht)).mono (fun _ h ↦ seg h))
  have hd (t : ℝ) (ht : t ∈ Ioo a 0) : HasDerivAt F 0 t := by
    have hi : t ∈ Ioo (-1:ℝ) 0 := ⟨lt_trans (by norm_num : (-1:ℝ) < a) ht.1,ht.2⟩
    have hm : t ∈ T := seg ⟨ht.1.le,ht.2.le⟩
    have hxt := (T.hasDeltaDerivAt_iff_hasDerivWithinAt (sigma_left hi)).mp
      (hx.1.deltaDifferentiableAt t (memκ hm)).hasDeltaDerivAt
    have nh : (T : Set ℝ) ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds hi.1 hi.2)
      (fun _ h ↦ Or.inl ⟨h.1.le,h.2.le⟩)
    have hh := (hasDerivAt_id t).mul (hxt.hasDerivAt nh).exp
    have he := flux_constant hx hm
    rw [hv] at he
    norm_num [p₁,ht.2,a] at he
    change HasDerivAt F (1 * Real.exp (x t) + t * (Real.exp (x t) * T.deltaDeriv x t)) t at hh
    have he0 : 1 + t * T.deltaDeriv x t = 0 := by linarith
    convert hh using 1
    linear_combination -Real.exp (x t) * he0
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) (by norm_num : a < 0) hc hd
  norm_num [F,h0,a] at he

theorem first_no_book : ¬ ∃ x, BookSolution p₁ 0 0 x ∧ x a = 0 ∧ T.deltaDeriv x a = 2 := by
  rintro ⟨x,h,h0,hv⟩
  exact first_no_afts ⟨x,h.toAFTS,h0,hv⟩

theorem first_inv_not_rd : ¬ T.IsRdContinuous (fun t ↦ (p₁ t)⁻¹) := by
  intro hi
  exact first_no_afts (exists_isSolution ⟨first_hyp.1,first_hyp.2.2.1,first_hyp.2.1,hi⟩
    first_hyp.2.2.2 (memκ a_mem) 0 2)

theorem second_afts : ∃ x, IsSolution T p₂ 0 0 x ∧ x a = 0 ∧ T.deltaDeriv x a = 1 :=
  exists_isSolution second_corrected_hyp second_hyp.2.2.2 (memκ a_mem) 0 1

theorem second_no_book : ¬ ∃ x, BookSolution p₂ 0 0 x ∧ x a = 0 ∧ T.deltaDeriv x a = 1 := by
  rintro ⟨x,h,_,hv⟩
  have he (t : ℝ) (ht : t ∈ T) := flux_constant h.toAFTS ht
  have hz := he 0 zero_mem
  rw [hv] at hz
  norm_num [p₂,a] at hz
  have hc := (h.cont 0 (memκ zero_mem)).tendsto
  have hm : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ T.kappa ∧ t < 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t h0 h1
    exact ⟨memκ (Or.inl ⟨h1.le,h0.le⟩),h0⟩
  have lim := hc.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (hm.mono fun _ h ↦ h.1)))
  have hc1 : Tendsto (T.deltaDeriv x) (𝓝[<] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm] with t ht
    have hh := he t (T.kappa_subset ht.1)
    rw [hv] at hh
    simpa [p₂,ht.2,a] using hh.symm
  have eq := tendsto_nhds_unique lim hc1
  linarith

#print axioms first_hyp
#print axioms second_hyp
#print axioms second_corrected_hyp
#print axioms first_no_afts
#print axioms first_no_book
#print axioms first_inv_not_rd
#print axioms second_afts
#print axioms second_no_book

end
end TimeScale.SelfAdjoint.Counterexamples45
