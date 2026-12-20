import RenewableSelfRevision.Ensemble.Dwell

open Real Set MeasureTheory Finset
open RenewableSelfRevision.Hardware RenewableSelfRevision.Hardware.Bearing
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive
open Sites

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (c : Drive) (C : Collar V) (M : Marks V μ) {x z a χ : ℝ} {d m n : ℕ}

def dry := [c.w,(c.h+c.l)/2]
def wet (d : ℕ) := [c.w,c.a,c.k^d,aligned c.h c.l c.p₀/2,c.γ]
theorem admission (d : ℕ) :
    0 < c.dry.prod ∧ 0 < (c.wet d).prod := by
  have hw := c.hw
  have ha := c.ha
  have hk := c.hk
  have hh := c.hl.trans c.hh
  have hl := c.hl
  have hγ := c.hγ
  have hp := (calibration c.hl c.hh c.hp₀ c.hp).1
  simp only [dry,wet,List.prod_cons,List.prod_nil]
  constructor <;> positivity

def lowerPrice (d m : ℕ) (a z : ℝ) :=
  min (c.dry.prod*a*z^m) ((c.wet d).prod*(a^(d+2)*z^m))

theorem lp {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    0 < c.lowerPrice d m a z := by
  obtain ⟨hl,hh⟩ := c.admission d
  exact lt_min (by positivity) (by positivity)

/-- One actual patch, with independent incident hits at the site input.
At each dry age a direct and an empowered paid subevent feed the same
two primary and marked tests. -/
theorem deposit (h : C.gap d) (hm : C.sites.card ≤ m)
    (p : C.graph.Walk C.outer C.port) (hp : p.length = d)
    (hx : 0 < x) (ha : 0 < a) (hz : z ∈ Set.Ioc (0:ℝ) 1)
    (hr : ∀ j ∈ C.sites, a*x ≤ μ.real (M.hit j) ∧ z ≤ 1-μ.real (M.hit j))
    (hu : ∀ j ∈ C.sites, μ.real (M.hit j) ≤ x)
    {A B P J : Set Ω} (hA : Charged μ (M.pattern C.sites (C.sitesFor p .blind)) c.dry A)
    (hB : Charged μ (M.pattern C.sites (C.sitesFor p .renew)) (c.wet d) B)
    (hχ : χ ∈ Set.Icc (0:ℝ) 1)
    (h₁ : μ.real A*c.base^n ≤ μ.real (P \ enabled C M .renew))
    (h₂ : μ.real B*c.after χ true n ≤ μ.real (P ∩ enabled C M .renew))
    (h₃ : μ.real (P \ enabled C M .renew) ≤ μ.real (M.hit C.port)*c.base^(n-1))
    (h₄ : μ.real (P ∩ enabled C M .renew) ≤ μ.real (enabled C M .renew)*c.after χ true n)
    (h₅ : MeasurableSet (P ∩ enabled C M .renew))
    {m₀ : ℕ} (ht : ∃ last : Bool, μ.real B*χ^n*c.marked.frequent n (true,last) (n/m₀) ≤ μ.real J)
    (hj : J ⊆ P ∩ enabled C M .renew) :
    let k := c.lowerPrice d m a z
    Trial c χ (k*x) (k*x^(d+2)) x ((m.choose (d+2):ℝ)*x^(d+2)) m₀ n (μ.real P) (μ.real J) := by
  intro k
  have hd : k*x ≤ μ.real A := by
    have hh := (mul_le_mul_of_nonneg_left (lower C M .blind h hm p hp hx ha hz hr)
      (c.admission d).1.le).trans (debit hA Subset.rfl)
    rw [grains,pow_one,pow_one,←mul_assoc,←mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hx.le).trans hh
  have hw : k*x^(d+2) ≤ μ.real B := by
    have hh := (mul_le_mul_of_nonneg_left (lower C M .renew h hm p hp hx ha hz hr)
      (c.admission d).2.le).trans (debit hB Subset.rfl)
    rw [grains,←mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans hh
  have he := upper C M .renew h hm hx.le hu
  have hb := c.base_pos
  have hp' : 0 ≤ c.after χ true n := by
    have hs (i) := (reserve_span hb.le (Ioo_subset_Icc_self c.hu)
      c.excess.le (Ioo_subset_Icc_self c.valid_q) i)
    have ht (i) : 0 ≤ runs c.base c.u c.v c.q i true := (hs i).1.trans (hs i).2.1
    exact (mul_nonneg (pow_nonneg hχ.1 _) (ht n)).trans (Wear.intact hχ hb.le ht n)
  have he' := h₄.trans (mul_le_mul_of_nonneg_right he hp')
  have hf : μ.real (P \ enabled C M .renew) + μ.real (P ∩ enabled C M .renew) = μ.real P := by
    rw [←measureReal_union (Set.disjoint_left.mpr fun _ h h' => h.2 h'.2) h₅]
    congr 1
    grind
  refine ⟨?_,?_,?_,(measureReal_mono hj).trans he'⟩
  · rw [←hf]
    exact add_le_add ((mul_le_mul_of_nonneg_right hd (by positivity)).trans h₁)
      ((mul_le_mul_of_nonneg_right hw hp').trans h₂)
  · rw [←hf]
    exact add_le_add (h₃.trans (mul_le_mul_of_nonneg_right (hu _ C.aperture) (by positivity))) he'
  obtain ⟨last,h⟩ := ht
  let f := c.marked.frequent n (true,last) (n/m₀)
  rcases le_total 0 f with hf|hf
  · exact ⟨last,(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
      (pow_nonneg hχ.1 _)) hf).trans h⟩
  have hh : 0 < k := c.lp ha hz.1
  exact ⟨last,(mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity)
    (pow_nonneg hχ.1 _)) hf).trans measureReal_nonneg⟩

end RenewableSelfRevision.Ensemble.Drive
