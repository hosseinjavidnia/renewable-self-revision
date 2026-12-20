import RenewableSelfRevision.Hardware.Bearing

open Set Real Filter Topology
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

def bern (p : ℝ) (i : Bool) : ℝ := if i then p else 1-p
def stroke (h l : ℝ) (r e : Bool) := if r = e then h else l

def firstMass (h l p : ℝ) (mount r mode : Bool) :=
  ∑ e : Bool, ∑ z : Bool, if imprint r (torque mount e z) mount = mode then
    (1/2:ℝ)*bern p z*stroke h l r e else 0

/-- Average over the effective sign and registration error. This already
conditions on a particular starting face, including the positive one. -/
theorem first_eq (h l p : ℝ) (mount r mode : Bool) :
    firstMass h l p mount r mode =
      if mode then aligned h l p else inverted h l p := by
  cases mount <;> cases r <;> cases mode <;>
    simp [firstMass,bern,stroke,torque,imprint,times,aligned,inverted] <;> ring

def direct (g h l : ℝ) := g*(h+l)/2
def test (g s h l p : ℝ) := g*s*(p*h+(1-p)*l)

/-- Across a fresh fair sign, a past randomised rule can choose positive
with probability a after seeing positive and b after seeing negative. -/
def clamp (g s h l p a b : ℝ) :=
  g*s/2 * (p*(a*h+(1-a)*l)+(1-p)*(b*h+(1-b)*l) +
             p*(b*l+(1-b)*h)+(1-p)*(a*l+(1-a)*h))

theorem greedy {g s h l p a b : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s)
    (hl : l ≤ h) (hp : 1/2 ≤ p) (ha : a ≤ 1) (hb : 0 ≤ b) :
    clamp g s h l p a b ≤ test g s h l p ∧
    clamp g s h l p 1 0 = test g s h l p := by
  have he : test g s h l p-clamp g s h l p a b =
      g*s*(p-1/2)*(h-l)*(1-a+b) := by unfold clamp test;ring
  refine ⟨sub_nonneg.mp (he.symm ▸ ?_),by unfold clamp test;ring⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg hs) (sub_nonneg.mpr hp))
    (sub_nonneg.mpr hl)) (add_nonneg (sub_nonneg.mpr ha) hb)

/-- An uncorrelated replacement mark leaves an independent fair mounting
even after conditioning on orientation and first service. Average over it. -/
theorem blind (g s h l p a b : ℝ) :
    (clamp g s h l p a b + clamp g s h l (1-p) a b)/2 = s*direct g h l ∧
    clamp g 1 h l p a a = direct g h l := by
  unfold clamp direct; constructor <;> ring

def powered (h l p : ℝ) (mount r y : Bool) :=
  ∑ e : Bool, ∑ z : Bool,
    (1/2:ℝ)*bern p z*stroke h l (times (torque mount e z) (times y r)) e

theorem powered_eq (g s h l p : ℝ) (mount r y : Bool) :
    g*s*powered h l p mount r y =
      test g s h l (if imprint r y mount then p else 1-p) := by
  unfold powered stroke
  simp_rw [response]
  generalize imprint r y mount = b
  cases b <;> simp [test,bern] <;> exact Or.inl (by ring)

def change (g s u h l p : ℝ) (mount r y last : Bool) :=
  ∑ e : Bool, ∑ z : Bool,
    if e ≠ last ∧ times (torque mount e z) (times y r) = e then
       (1/2:ℝ)*u*g*s*bern p z * stroke h l e e else 0

theorem change_eq (g s u h l p : ℝ) {mount r y : Bool} (ha : imprint r y mount = true)
    (last : Bool) :
    change g s u h l p mount r y last = g*u*s*p*h/2 := by
  unfold change
  simp_rw [response,ha]
  cases last <;> simp [bern,stroke] <;> ring

theorem paired (mount e z r y : Bool) :
    times (torque mount e z) (times y r) ≠ times (torque mount (!e) z) (times y r) := by
  cases mount <;> cases e <;> cases z <;> cases r <;> cases y <;> decide

end RenewableSelfRevision.Hardware.Bearing
