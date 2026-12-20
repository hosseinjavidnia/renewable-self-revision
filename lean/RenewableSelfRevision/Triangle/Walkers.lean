import RenewableSelfRevision.Triangle.Words

/-!
Derive two multipliers by lifting one-dimensional modes. This file uses
the four-offer average, without invoking the trigonometric eigenpair
proofs, stationary-flow optimization, or completeness of a spectral basis.
-/
noncomputable section
namespace RenewableSelfRevision.Triangle.Walkers
open Real

def Mode (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ x : ℝ, f (x+1) + f (x-1) = 2*r*f x

def det (f g : ℝ → ℝ) (x y : ℝ) := f x*g y - f y*g x

theorem collision (f g : ℝ → ℝ) (x : ℝ) : det f g x x = 0 := sub_self _

theorem two_modes {f g : ℝ → ℝ} {a c : ℝ} (hf : Mode f a) (hg : Mode g c) (x y : ℝ) :
    plane (det f g) x y = ((a+c)/2)*det f g x y := by
  unfold plane det
  linear_combination (g y / 4) * hf x - (g x / 4) * hf y +
    (f x / 4) * hg y - (f y / 4) * hg x

def fromLine (b : ℕ) (f : ℝ → ℝ → ℝ) (i j : ℝ) := f (i+1) ((b:ℝ)+2-j)

theorem index (b i j : ℕ) :
    i+j ≤ b ↔ i+1 < b+2-j ∧ b+2-j ≤ b+2 ∧ 1 ≤ i+1 := by omega

theorem inverse {b x y : ℕ} (hx : 1 ≤ x) (h : x < y) (hy : y ≤ b+2) :
    (x-1)+(b+2-y) ≤ b ∧ (x-1)+1 = x ∧ b+2-(b+2-y) = y := by omega

theorem reflection (b : ℕ) (f : ℝ → ℝ → ℝ) (i j : ℝ) :
    plane (fromLine b f) i j = plane f (i+1) ((b:ℝ)+2-j) := by
  unfold plane fromLine
  rw [show i-1+1 = i+1-1 by ring, show (b:ℝ)+2-(j+1) = b+2-j-1 by ring,
      show (b:ℝ)+2-(j-1) = b+2-j+1 by ring]
  ring

theorem lift_pair {b : ℕ} {f g : ℝ → ℝ} {a c q : ℝ}
    (hf : Mode f a) (hg : Mode g c)
    (fs : ∀ x, f ((b:ℝ)+3-x) = -f x)
    (gs : ∀ x, g ((b:ℝ)+3-x) = g x)
    (fw : f 0 = q * f 1) (gw : g 0 = q * g 1)
    (s : State) (h : Valid b s) :
    kernel b q (grid (fromLine b (det f g))) s =
      ((a+c)/2)*grid (fromLine b (det f g)) s := by
  have sym (x y : ℝ) : fromLine b (det f g) x y = fromLine b (det f g) y x := by
    have e (z : ℝ) : (b:ℝ)+2-z = b+3-(z+1) := by ring
    simp only [fromLine,det,e,fs,gs]; ring
  have edge (x y : ℝ) (e : x+y = (b:ℝ)+1) : fromLine b (det f g) x y = 0 := by
    unfold fromLine
    rw [show (b:ℝ)+2-y = x+1 by linarith, collision]
  have wall (y : ℝ) : fromLine b (det f g) (-1) y = q * fromLine b (det f g) 0 y := by
    simp only [fromLine,det,neg_add_cancel,zero_add,fw,gw]; ring
  rw [ghost sym edge wall h,reflection,two_modes hf hg]
  rfl

def sine (t x : ℝ) := sin (t*x)
def cosine (t x : ℝ) := cos (t*(x-1/2))

theorem sine_mode (t : ℝ) : Mode (sine t) (cos t) := by
  intro x
  simp only [sine,mul_add,mul_sub,mul_one,sin_add,sin_sub]; ring

theorem cosine_mode (t : ℝ) : Mode (cosine t) (cos t) := by
  intro x
  unfold cosine
  rw [show t*(x+1-1/2) = t*(x-1/2)+t by ring,
      show t*(x-1-1/2) = t*(x-1/2)-t by ring,cos_add,cos_sub]; ring

def killed (b : ℕ) := grid (fromLine b (det (sine (2*u b)) (sine (u b))))
def held (b : ℕ) := grid (fromLine b (det (cosine (2*k b)) (fun _ => 1)))

theorem killed_eigen (b : ℕ) (s : State) (h : Valid b s) :
    kernel b 0 (killed b) s = factorA b * killed b s := by
  have fs (x : ℝ) : sine (2*u b) ((b:ℝ)+3-x) = -sine (2*u b) x := by
    unfold sine
    rw [show 2*u b*((b:ℝ)+3-x) = 2*π-2*u b*x by linear_combination 2 * level_u b,
      sin_two_pi_sub]
  have gs (x : ℝ) : sine (u b) ((b:ℝ)+3-x) = sine (u b) x := by
    unfold sine
    rw [mul_sub,level_u,sin_pi_sub]
  rw [factorA,add_comm]
  exact lift_pair (sine_mode _) (sine_mode _) fs gs (by simp [sine]) (by simp [sine]) s h

theorem held_eigen (b : ℕ) (s : State) (h : Valid b s) :
    kernel b 1 (held b) s = factorB b * held b s := by
  have fs (x : ℝ) : cosine (2*k b) ((b:ℝ)+3-x) = -cosine (2*k b) x := by
    unfold cosine
    rw [show 2*k b*((b:ℝ)+3-x-1/2) = π-2*k b*(x-1/2) by
      linear_combination 2 * level_k b,cos_pi_sub]
  have fw : cosine (2*k b) 0 = 1*cosine (2*k b) 1 := by
    unfold cosine
    rw [show 1-(1:ℝ)/2=1/2 by ring,zero_sub,mul_neg,cos_neg,one_mul]
  have hm : Mode (fun _ => 1) 1 := fun _ => by norm_num
  rw [factorB,add_comm]
  exact lift_pair (cosine_mode _) hm fs (fun _ => rfl) fw (by norm_num) s h

theorem angles {b : ℕ} {s : State} (h : Valid b s) :
    (0:ℝ) < s.1+1 ∧ s.1+1 < (b:ℝ)+2-s.2 ∧ (b:ℝ)+2-s.2 < b+3 := by
  have hs : (s.1:ℝ)+s.2 ≤ b := by unfold Valid at h; exact_mod_cast h
  have : (0:ℝ) ≤ s.2 := Nat.cast_nonneg _
  exact ⟨by positivity,by linarith,by linarith⟩

theorem killed_pos (b : ℕ) : PositiveOn b (killed b) := by
  intro s h
  obtain ⟨hx,hxy,hy⟩ := angles h
  let x := (s.1:ℝ)+1
  let y := (b:ℝ)+2-s.2
  have hu := u_pos b
  have l : 0 < u b*x := mul_pos hu hx
  have m : u b*x < u b*y := mul_lt_mul_of_pos_left hxy hu
  have r : u b*y < π := (mul_lt_mul_of_pos_left hy hu).trans_eq (level_u b)
  have hc := cos_lt_cos_of_nonneg_of_le_pi l.le r.le m
  have hp := mul_pos (sin_pos_of_pos_of_lt_pi l (m.trans r)) (sin_pos_of_pos_of_lt_pi (l.trans m) r)
  change 0 < sin (2*u b*x)*sin (u b*y) - sin (2*u b*y)*sin (u b*x)
  rw [mul_assoc, mul_assoc (2:ℝ) (u b) y,sin_two_mul,sin_two_mul]
  convert mul_pos (show (0:ℝ) < 2 by norm_num) (mul_pos hp (sub_pos.mpr hc)) using 1
  ring

theorem held_pos (b : ℕ) : PositiveOn b (held b) := by
  intro s h
  obtain ⟨_,hxy,_⟩ := angles h
  have l : (0:ℝ) ≤ s.1+1-1/2 := by linarith [Nat.cast_nonneg (α := ℝ) s.1]
  have r : (b:ℝ)+2-s.2-1/2 ≤ b+2 := by linarith [Nat.cast_nonneg (α := ℝ) s.2]
  have hk := k_pos b
  have hr := (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2*k b)).trans_eq
    (show 2*k b*((b:ℝ)+2) = π by linear_combination 2 * level_k b)
  have hc := cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg (by positivity : 0 ≤ 2*k b) l) hr
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (1/2)) (by positivity))
  simpa only [held, grid, fromLine, det, cosine, mul_one, sub_pos] using hc

end RenewableSelfRevision.Triangle.Walkers
