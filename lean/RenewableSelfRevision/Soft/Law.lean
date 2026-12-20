import RenewableSelfRevision.Soft.Upper
import RenewableSelfRevision.Joint.Floor

/-! Any adaptive family satisfying the local tilted branch inequality has
the same critical cost as its available hard reference. The lower test
requires actual realizability and allows an entry and a terminal cost. -/
noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Coefficient Joint Upper
open scoped InnerProductSpace
variable {S A X ι E V W κ : Type*} [Fintype W] [Nonempty W] [Fintype κ]
    [Fintype A] [Fintype S] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def symmetric (size : V → ℝ) (n : ℕ) (ε : ℝ) (v : V) := size v ≤ n*ε

omit [FiniteDimensional ℝ V] in
theorem symmetric_window {size : V → ℝ} {D : ℝ} (hd : Gauge size D) (g : V →L[ℝ] ℝ) :
    window (symmetric size) g := by
  refine ⟨‖g‖*D,?_⟩
  intro n ε _ v h
  have he := (g.le_opNorm v).trans (mul_le_mul_of_nonneg_left
    ((hd.large v).trans (mul_le_mul_of_nonneg_left h hd.pos.le)) (norm_nonneg _))
  rw [Real.norm_eq_abs] at he
  linarith [(abs_le.mp he).1]

variable (Q : Law S A) (o : S) (Y : S → A → E)
    (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
    (M : Perron.Block W A) (f : S → W) (J : W → A → V) (t : V →L[ℝ] ℝ) (r : V)
    (service : ℝ → S → List A → Prop) (size : V → ℝ)
    (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
    {G : Set (ι → ℝ)} {p γ K D : ℝ} {e : ℝ → ℝ} {Z : Entry.Experiment}

def costLimit (Z : Entry.Experiment) (b c : ℝ) :=
  0 < c ∧ (∀ᶠ B in atTop, finiteRate (Entry.gammaHi Z B) ∧ finiteRate (Entry.gammaLo Z B)) ∧
  Tendsto (fun B => B^2 * (b - (Entry.gammaHi Z B).toReal)) atTop (𝓝 c) ∧
  Tendsto (fun B => B^2 * (b - (Entry.gammaLo Z B).toReal)) atTop (𝓝 c)

theorem adaptive
    (hl : lift Q Y P M f J t r) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hg : Geometry G γ)
    (hs : Gauge size D) (hr : Readiness Q service L R G e) (hc : circulating Q R)
    (hp : 0 ≤ p) (hp' : p < 1)
    (h : admissible_mass Q Y ℓ P (basePrice M J t r) (logVector M f J t) t p G e K X
      (symmetric size) Z)
    (hz : Entry.Growing Z) (hreal : Entry.LowerTest (Joint.physical M f)
      (counted Q Y P service size) Z) :
    costLimit Z (basePrice M J t r) (cost Q o Y P ℓ G) := by
  have hf := bounds Q o Y P M f J t r service size L R ℓ G hl hy hL he hg hs hr
  have hn := strict Q o Y R ℓ P hg he hc
  refine ⟨neg_pos.mpr hn,(estimates o h hy hg hp hp' hr.vanish hr.nonneg (symmetric_window hs t)
    ?_ hf hz hreal).capacity⟩
  intro a ha
  obtain ⟨z,hz'⟩ := (ciInf_lt_iff (pressure_lower_bound Q o Y ℓ P hg)).mp ha
  exact ⟨z,symmetric_window hs _,hz'⟩

def minimum (n : ℕ) (ε v : ℝ) := -v ≤ n*ε

theorem minimum_window {t : ℝ →L[ℝ] ℝ} (ht : 0 ≤ t 1) : window minimum t := by
  refine ⟨t 1,?_⟩
  intro n ε _ v hv
  have he : t v = v * t 1 := by simpa using t.map_smul v (1:ℝ)
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hv ht]

variable (l : Unit → E →L[ℝ] ℝ) (P₁ : E →L[ℝ] ℝ) (J₁ : W → A → ℝ)
    (t₁ : ℝ →L[ℝ] ℝ) (r₁ : ℝ) (R₁ : Unit → S → A → List ℝ)

theorem adaptive_minimum
    (hl : lift Q Y P₁ M f J₁ t₁ r₁) (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R₁ j) i a = l j (Y i a))
    (hr : Readiness Q service L R₁ (Service.box Unit) e) (hc : circulating Q R₁)
    (ht : 0 ≤ t₁ 1) (hm : 0 ≤ covariance Q o Y P₁ (l ()))
    (hp : 0 ≤ p) (hp' : p < 1)
    (h : admissible_mass Q Y l P₁ (basePrice M J₁ t₁ r₁) (logVector M f J₁ t₁) t₁ p
      (Service.box Unit) e K X minimum Z)
    (hz : Entry.Growing Z) (hreal : Entry.LowerTest (Joint.physical M f)
      (minimumRequest Q Y P₁ service) Z) :
    costLimit Z (basePrice M J₁ t₁ r₁)
      (Multiplier.lawVariance Q o Y l / 2 * Multiplier.K (Multiplier.lawFraction Q o Y l P₁)) := by
  have hf := minimum_bounds Q o Y P₁ M f J₁ t₁ r₁ service L R₁ l hl hy hL he hr hc ht hm
  have hg := Service.box_geometry (κ := Unit)
  have hn := strict Q o Y R₁ l P₁ hg he hc
  have hv := Multiplier.variance_positive Q o Y l R₁ he hc
  rw [← Multiplier.scalar_cost Q o Y l P₁ hv]
  refine ⟨neg_pos.mpr hn,(estimates o h hy hg hp hp' hr.vanish hr.nonneg (minimum_window ht)
    ?_ hf hz hreal).capacity⟩
  intro a ha
  obtain ⟨z,hz',hpz⟩ := Multiplier.one_sided Q o Y l P₁ hv hm (neg_lt_neg ha)
  exact ⟨z,minimum_window (by simpa using hz'),neg_lt_neg_iff.mp hpz⟩

end RenewableSelfRevision.Soft
