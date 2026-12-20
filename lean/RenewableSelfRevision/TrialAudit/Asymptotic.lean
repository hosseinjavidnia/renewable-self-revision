import RenewableSelfRevision.TrialAudit.Ensemble
noncomputable section
namespace RenewableSelfRevision.TrialAudit
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped Classical

open HistoricalFormation
variable {r t h q : ℕ → ℝ} {a s η f : ℝ}

theorem clear {m : ℕ → ℕ} (ht : ∀ n, t n ≤ 1)
    (hu : Tendsto (fun n => (m n:ℝ)*t n) atTop atTop) :
    Tendsto (fun n => offered (m n) (t n)) atTop (𝓝 1) := by
  simpa [offered] using (many ht hu).const_sub 1

theorem limiting (s η f : ℝ) (hr : Tendsto r atTop (𝓝 a)) (ha : 0 < a)
    (hr' : ∀ n, r n ≤ 1) (ht : ∀ n, t n ≤ 1) (hh : ∀ n, h n ≤ 1) (hq : ∀ n, q n ≤ 1)
    (ht' : Tendsto (fun n : ℕ => n*t n) atTop atTop)
    (hh' : Tendsto (fun n : ℕ => n*h n) atTop atTop)
    (hq' : Tendsto (fun n : ℕ => n*q n) atTop atTop) :
    Tendsto (fun n => lowerRate n s η (r n) (t n) (h n) (q n) f) atTop
      (𝓝 (s*η*f^2*(1-f)^2*a)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hn).const_sub 1
  have hz : Tendsto (fun n : ℕ => ((n-1 : ℕ):ℝ)*r n) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).atTop_mul_pos ha hr
  have hw := (hr.const_mul (s*η*f^2*(1-f)^2)).mul (clear (m:=fun n => n-1) hr' hz)
  have he := ((hw.mul ((clear (m:=id) ht ht').pow 2)).mul (clear (m:=id) hh hh')).mul
    ((clear (m:=id) hq hq').pow 2)
  simpa [lowerRate,other] using hx.mul he

theorem event_upper {n : ℕ} {p : ℝ} (hu : p ≤ 1) :
    offered n p ≤ n*p := by
  have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) n
  rw [←sub_eq_add_neg] at hh
  unfold offered; linarith
theorem no_direct (hp : ∀ n, 0 ≤ q n) (hu : ∀ n, q n ≤ 1)
    (hh : Tendsto (fun n : ℕ => n*q n) atTop (𝓝 0)) :
    Tendsto (fun n => offered n (q n)^2) atTop (𝓝 0) := by
  have he (n) : 0 ≤ offered n (q n) := sub_nonneg.mpr (pow_le_one₀
    (sub_nonneg.mpr (hu n)) (sub_le_self 1 (hp n)))
  simpa using (squeeze_zero he (fun n => event_upper (hu n)) hh).pow 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Type} [Fintype S] {d : Ω → Net S} {seed : S}
    {p r t h q : ℝ} {A : Set Ω}
theorem direct (L : Law d seed A μ s η p r t h q f) :
    μ.real {w | (∃ i, (d w).switch i false) ∧ (∃ i, (d w).switch i true)} =
      offered (Fintype.card S) q ^ 2 := by
  let E := qualify d seed A
  have he := L.independent.meas_biInter ({7,8}:Finset (Fin 10))
  have hi : (⋂ i ∈ ({7,8}:Finset (Fin 10)), E i) = E 7 ∩ E 8 := by simp
  change μ (⋂ i ∈ ({7,8}:Finset (Fin 10)), E i) = ∏ i ∈ ({7,8}:Finset (Fin 10)), μ (E i) at he
  rw [hi,Finset.prod_pair (by decide : (7:Fin 10) ≠ 8)] at he
  change μ.real (E 7 ∩ E 8) = _
  rw [measureReal_def,he,ENNReal.toReal_mul,←measureReal_def,←measureReal_def]
  rw [show μ.real (E 7) = _ from (L.change false).chance,
      show μ.real (E 8) = _ from (L.change true).chance,sq]

end RenewableSelfRevision.TrialAudit
