import RenewableSelfRevision.Response.Importance
import RenewableSelfRevision.Commit.Sketch

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response RenewableSelfRevision.Commit
open scoped RealInnerProductSpace

def secondRow (b : ℝ) : V →L[ℝ] ℝ := b • EuclideanSpace.proj true

theorem row_covariance (a b w v : ℝ) (x y : V) :
    w*(sketch a x)*(sketch a y) + v*(secondRow b x)*(secondRow b y) =
      ⟪(w*a^2) • Q x + (v*b^2) • P x,y⟫ := by
  rw [euclid]
  simp [sketch,secondRow]
  ring

def covariance (a b : ℝ) : V →L[ℝ] V := a • Q + b • P

theorem covariance_rank {a : ℝ} (ha : 0 < a) (x : V) :
    (∃ y, covariance a 0 y = x) ↔ x true = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [covariance]
  intro h
  refine ⟨a⁻¹ • x,?_⟩
  ext j
  cases j <;> simp [covariance,h,ha.ne']

theorem full_rank {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : V) :
    ∃ y, covariance a b y = x := by
  refine ⟨a⁻¹ • Q x + b⁻¹ • P x,?_⟩
  ext j
  cases j <;> simp [covariance,ha.ne',hb.ne']

theorem unique_projection {M N : V →L[ℝ] V} (hp : Projector M) (hq : Projector N)
    (h : ∀ x, (∃ y, M y = x) ↔ ∃ y, N y = x) : M = N := by
  have hh (x : V) : M (N x) = N x := by
    obtain ⟨y,hy⟩ := (h _).mpr ⟨x,rfl⟩
    rw [←hy,hp.fixed]
  have hg (x : V) : N (M x) = M x := by
    obtain ⟨y,hy⟩ := (h _).mp ⟨x,rfl⟩
    rw [←hy,hq.fixed]
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ (fun y => ?_)
  rw [←hg x,hq.adj,hp.adj,hh,←hq.adj]

theorem turnover {w v a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (hw : 0 < w) (hv : 0 < v)
    {M N : V →L[ℝ] V} (hm : Projector M) (hn : Projector N)
    (hM : ∀ x, (∃ y, M y = x) ↔ ∃ y, covariance (w*a^2) (v*b^2) y = x)
    (hN : ∀ x, (∃ y, N y = x) ↔ ∃ y, covariance (w*a^2) 0 y = x) :
    A - M = 0 ∧ A - N = P := by
  have h1 := (selection ha hw).1
  have h2 := mul_pos hv (sq_pos_of_ne_zero hb)
  have he : M = A := by
    apply unique_projection hm project.1
    intro x
    exact iff_of_true ((hM x).mpr (full_rank h1 h2 x)) ⟨x,rfl⟩
  have hf : N = Q := by
    apply unique_projection hn project.2.2.1
    intro x
    rw [hN,covariance_rank h1]
    constructor
    · intro h
      refine ⟨x,?_⟩
      ext j
      cases j <;> simp [h]
    rintro ⟨y,rfl⟩
    simp
  rw [he,hf,Q,sub_self,sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem sketch_formula (b : ℝ) (g : V) :
    importance A (sketch b) g = min 1
      (b^2*(g false)^2 / (1 + (g false)^2 + (g true)^2)) := by
  simp [importance,sketch,energy,mul_pow,add_assoc]

theorem positive_trace {b d f G : ℝ} {g : V} (hb : 0 < d) (h : d ≤ b)
    (hf : 0 < f) (hg : f ≤ |g false|) (hG : ‖g‖ ≤ G) :
    let lo := min 1 (d^2*f^2/(1+G^2))
    0 < lo ∧ importance A (sketch b) g ∈ Set.Icc lo 1 := by
  refine ⟨by positivity,?_,min_le_left ..⟩
  rw [sketch_formula,add_assoc,←energy]
  apply min_le_min le_rfl
  have he := pow_le_pow_left₀ hf.le hg 2
  rw [sq_abs] at he
  exact div_le_div₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ hb.le h 2) he (by positivity) (by positivity))
    (by positivity) (by gcongr)



theorem advance {ρ z s : ℝ} (hr : ρ ∈ Set.Ioc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Ioc 0 1) : (1-ρ)*z + ρ*s ∈ Set.Ioc 0 1 := by
  have hn := sub_nonneg.mpr hr.2
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hn hz.1) (mul_pos hr.1 hs.1),
    (add_le_add (mul_le_of_le_one_right hn hz.2)
      (mul_le_of_le_one_right hr.1.le hs.2)).trans_eq (by ring)⟩

theorem recurrent {ρ z : ℝ} {signal : ℕ → ℝ} (hr : ρ ∈ Set.Ioc 0 1)
    (hz : z ∈ Set.Icc 0 1) (hs : ∀ i, signal i ∈ Set.Ioc 0 1) (n : ℕ) :
    average ρ z signal (n+1) ∈ Set.Ioc 0 1 := by
  induction n with
  | zero => exact advance hr hz (hs _)
  | succ n ih => exact advance hr ⟨ih.1.le,ih.2⟩ (hs _)

theorem round_up {z : ℝ} {m : ℕ} (hm : 0 < m) (hz : z ∈ Set.Ioc 0 1) :
    ∃ k : Fin (m+1), (k.val:ℝ)/m ∈ Set.Ioc 0 1 ∧
      z ≤ (k.val:ℝ)/m ∧ (k.val:ℝ)/m-z < 1/(m:ℝ) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hh : ⌈z*m⌉₊ ≤ m := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hz.2)
  have he := (le_div_iff₀ hp).mpr (Nat.le_ceil (z*m))
  refine ⟨⟨_,Nat.lt_succ_of_le hh⟩,
    ⟨hz.1.trans_le he,(div_le_one hp).mpr (by exact_mod_cast hh)⟩,he,?_⟩
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',add_comm (1:ℝ)]
  exact Nat.ceil_lt_add_one (mul_pos hz.1 hp).le

theorem stored {ρ z b : ℝ} {g : V} {m : ℕ} (hm : 0 < m)
    (hr : ρ ∈ Set.Ioc 0 1) (hz : z ∈ Set.Icc 0 1)
    (hb : 0 < b) (hg : g false ≠ 0) (f : Fin (m+1) → ℝ)
    (hf : ∀ i, 0 < f i) :
    let z' := (1-ρ)*z + ρ*importance A (sketch b) g
    ∃ k : Fin (m+1), (k.val:ℝ)/m ∈ Set.Ioc 0 1 ∧
      z' ≤ (k.val:ℝ)/m ∧ (k.val:ℝ)/m-z' < 1/(m:ℝ) ∧
      ∀ x, (∃ y, covariance (f k*b^2) 0 y = x) ↔ x true = 0 := by
  have hh := positive_trace hb le_rfl (abs_pos.mpr hg) le_rfl (le_refl ‖g‖)
  obtain ⟨k,h1,h2,h3⟩ := round_up hm
    (advance hr hz ⟨hh.1.trans_le hh.2.1,hh.2.2⟩)
  exact ⟨k,h1,h2,h3,covariance_rank (selection hb (hf k)).1⟩


end RenewableSelfRevision.JointLearning

