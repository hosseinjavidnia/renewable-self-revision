import RenewableSelfRevision.Recovery.Uniform
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Latches RenewableSelfRevision.JointLearning
namespace Forecast
variable {B : Tank} {d g α β s t : ℝ}

def plane (B : Tank) (d p g t u : ℝ) (L : Fin 4 → ℝ) (a b : ℝ) :=
  gradient (omega B d p u L) (mixedColumn B 50 4 1 d g t 1 p a b)

theorem normalized {u : ℝ} {L : Fin 4 → ℝ} (ha : Allowed B d p)
    (ht : 0 < t) (hC : 0 < C) (hx : (C+1)*t < 0.5)
    (hu : u ∈ Icc (0:ℝ) 1) (hs : |s| = 1)
    (hw : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      rows (env B d p) a (-b*(2*p-1)) C t
        (mixedBase B 50 4 1 d g t 1 p) (mixedColumn B 50 4 1 d g t 1 p a b))
    (hl : ∀ i, 0 ≤ mixedBase B 50 4 1 d g t 1 p i-L i ∧
      mixedBase B 50 4 1 d g t 1 p i-L i ≤ t^2) :
    let X := env B d p
    let scale := t * (u/baseMass X)
    let q := shortfall (start X) L
    let rate := plane B d p g t u L
    (0 < q 0 ∧ 0 < q 1 ∧ q 2 = 0 ∧ 0 < q 3) ∧
    |rate 1 0 - scale*(decline X 0 / 1000)| ≤ (3*C+2)*t^2 ∧
    |s*rate 0 s - scale*((2*p-1)*(decline X 3/2 - decline X 0 / 1000))| ≤ (3*C+2)*t^2 := by
  intro X F q r
  have hh : |(-s)*(2*p-1)| ≤ 1 := by
    rw [abs_mul,abs_neg,hs,one_mul,abs_le]
    constructor <;>linarith [ha.high.1,ha.high.2]
  have h₁ := hw 1 0 (by norm_num) (by norm_num)
  rw [neg_zero,zero_mul] at h₁
  obtain ⟨hb,hf⟩ := corrected ha ht hC hx hu (by norm_num) (by norm_num) h₁ hl
  have hg := (corrected ha ht hC hx hu (by norm_num) hh
    (hw 0 s (by norm_num) hs.le) hl).2
  obtain ⟨h0,h2⟩ := leading ha ((-s)*(2*p-1))
  rw [h0,←mul_assoc] at hf
  rw [h2,←mul_assoc] at hg
  refine ⟨hb,hf,?_⟩
  have hz : s^2=1 := by rw [←sq_abs,hs,one_pow]
  have he : s*r 0 s - F*((2*p-1)*(decline X 3/2 - decline X 0 / 1000)) =
      s*(r 0 s - F*(-s*(2*p-1)*(decline X 0/1000-decline X 3/2))) := by
    linear_combination -(F*(2*p-1)*(decline X 0/1000-decline X 3/2))*hz
  rw [he,abs_mul,hs,one_mul];exact hg

theorem signs {x y F a b E : ℝ} (hp : p ∈ Icc (0.995:ℝ) 1)
    (ha : a ∈ Ioc (2:ℝ) 4.1) (hb : 0.5 ≤ b) (hF : 0 < F)
    (he : E < 0.0005*F)
    (hx : |x - F*(a/1000)| ≤ E) (hy : |y - F*((2*p-1)*(b/2-a/1000))| ≤ E) :
    0.001*F < x ∧ 0.24*F < y ∧ x < 0.03*y := by
  have hh := mul_le_mul (show 0.99 ≤ 2*p-1 by linarith [hp.1])
    (show 0.2459 ≤ b/2-a/1000 by linarith [ha.2]) (by linarith [ha.2]) (by linarith [hp.1])
  have hm := mul_le_mul_of_nonneg_left hh hF.le
  have h₁ := mul_le_mul_of_nonneg_left ha.1.le hF.le
  have h₂ := mul_le_mul_of_nonneg_left ha.2 hF.le
  rw [abs_le] at hx hy
  exact ⟨by linarith,by linarith,by linarith⟩

end Forecast
end RenewableSelfRevision.Recovery
