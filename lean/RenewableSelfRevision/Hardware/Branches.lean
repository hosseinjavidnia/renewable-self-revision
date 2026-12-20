import RenewableSelfRevision.Hardware.Faces

namespace RenewableSelfRevision.Hardware.Branches

def split (w : List Bool) := [false::w, true::w]
def group : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (group n).flatMap split

theorem words (d : ℕ) (w : List Bool) : (group d).count w =
    if w.length = d then 1 else 0 := by
  induction d generalizing w with
  | zero =>
    cases w <;> simp [group]
  | succ d ih =>
    rw [group]
    have h (s : List (List Bool)) : (s.flatMap split).count w =
        match w with | [] => 0 | _::t => s.count t := by
      induction s with
      | nil => cases w <;> simp
      | cons x s hh =>
        rw [List.flatMap_cons, List.count_append,hh]
        cases w with
        | nil => simp [split]
        | cons b t =>
          cases b <;> by_cases he : x = t <;> simp [split,he] <;> omega
    rw [h]
    cases w <;> simp [ih]

theorem width (d : ℕ) : (group d).length = 2^d := by
  induction d with
  | zero => simp [group]
  | succ d ih =>
    have h (s : List (List Bool)) : (s.flatMap split).length = s.length*2 := by
      induction s <;> simp_all [split]
      omega
    rw [group,h,ih,pow_succ]

/-- At depth j, node i owns a half-open interval of length twice the
box count (two length units per box). Its centre is an integer. -/
def start (i t : ℕ) := 2*t*i
def centre (i t : ℕ) := start i t + t

theorem disjoint {i j : ℕ} (h : i < j) (t : ℕ) :
    start i t + 2*t ≤ start j t := by
  unfold start; nlinarith [Nat.mul_le_mul_left (2*t) h]

theorem split_length (i t : ℕ) :
    centre (2*i) t + t = centre i (2*t) ∧
    centre i (2*t) + t = centre (2*i+1) t ∧
    start i (2*t) = start (2*i) t ∧ start (2*i+1) t + 2*t = start i (2*t) + 2*(2*t) := by
  unfold start centre
  unfold start
  constructor
  · ring
  exact ⟨by ring, by ring, by ring⟩

/-- Two child routes of horizontal length 2^(D−j−1) + a unit drop.
Each carries at most D bits including the newly chosen position. -/
def translations (D : ℕ) :=
  ∑ j ∈ Finset.range D, 2^j * 2 * (2^(D-j-1)+1) * D

theorem bounded (D : ℕ) : translations D ≤ 2*D^2*2^D := by
  calc
    _ ≤ ∑ _j ∈ Finset.range D, 2 * 2^D * D := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_range.mp hj
      have h : 2^j*2*2^(D-j-1) = (2:ℕ)^D := by
        rw [←pow_succ,←pow_add,show j + 1 + (D-j-1) = D by omega]
      have h' : (2:ℕ)^j*2 ≤ 2^D := by rw [←pow_succ];gcongr <;> omega
      apply Nat.mul_le_mul_right
      rw [mul_add,mul_one,h]
      omega
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul];ring

end RenewableSelfRevision.Hardware.Branches
