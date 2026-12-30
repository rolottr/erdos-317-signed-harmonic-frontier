import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
Interval packing and ratio restrictions for the signed sums of Erdős 317.
The conclusions concern attainable values, counting equal representations once.
-/

namespace Local317
open Finset Nat Filter

def total {n : ℕ} (u : Fin n → ℤ) : ℚ :=
  ∑ i, (u i : ℚ) / ((i.val : ℚ) + 1)

def Signed (n : ℕ) (x : ℚ) : Prop :=
  ∃ u : Fin n → ℤ, (∀ i, u i ∈ ({-1, 0, 1} : Finset ℤ)) ∧ total u = x

theorem of_range {n : ℕ} (δ : Fin n → ℚ) (hd : Set.range δ ⊆ {-1, 0, 1}) :
    Signed n (∑ i, δ i / (i + 1)) := by
  have hex (i : Fin n) : ∃ t : ℤ, t ∈ ({-1, 0, 1} : Finset ℤ) ∧ (t : ℚ) = δ i := by
    rcases hd ⟨i, rfl⟩ with h | h | h
    · exact ⟨-1, by decide, by rw [h]; norm_num⟩
    · exact ⟨0, by decide, by rw [h]; norm_num⟩
    · exact ⟨1, by decide, by rw [h]; norm_num⟩
  choose u hu he using hex
  exact ⟨u, hu, sum_congr rfl fun i _ => by rw [he]⟩

private def rough (n m : ℕ) := univ.filter fun i : Fin n => ¬ i.val + 1 ∣ lcmUpto m

/-- Each denominator outside the smooth grid is a small multiple of the
first power of some prime exceeding m. -/
theorem rough_card (n m K : ℕ) (h : n < K * (m + 1)) :
    (rough n m).card ≤ primeCounting n * (K - 1) := by
  let f : ℕ × ℕ → ℕ := fun t => t.1 ^ (Nat.log t.1 m + 1) * t.2
  have hinj : Function.Injective (fun i : Fin n => i.val + 1) := by
    intro i j hij
    exact Fin.ext (Nat.add_right_cancel hij)
  have sub : (rough n m).image (fun i => i.val + 1) ⊆
      ((primesLE n) ×ˢ Ico 1 K).image f := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    have hnd := (mem_filter.mp hi).2
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hnd
    push Not at hnd
    obtain ⟨p, e, hp, he, hne⟩ := hnd
    rw [hp.pow_dvd_iff_le_factorization (lcmUpto_ne_zero _),
        factorization_lcmUpto _ hp] at hne
    have hdv := dvd_trans (pow_dvd_pow p (show Nat.log p m + 1 ≤ e by omega)) he
    have hpn := Nat.le_of_dvd (Nat.succ_pos i.val)
      (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero (Nat.log p m))) hdv)
    obtain ⟨j, hj⟩ := hdv
    have hjp : 0 < j := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hj; omega)
    have hjK : j < K := by
      by_contra! hK
      have hbad := Nat.mul_le_mul (Nat.lt_pow_succ_log_self hp.one_lt m) hK
      change (m + 1) * K ≤ p ^ (Nat.log p m + 1) * j at hbad
      rw [mul_comm K] at h
      omega
    exact mem_image.mpr ⟨(p,j), mem_product.mpr ⟨mem_primesLE.mpr ⟨by omega, hp⟩,
      mem_Ico.mpr ⟨hjp,hjK⟩⟩, hj.symm⟩
  rw [← card_image_of_injective _ hinj]
  exact (card_le_card sub).trans (card_image_le.trans (by
    rw [card_product, Nat.card_Ico, primesLE_card_eq_primeCounting]))

private theorem grid {n m : ℕ} (u v : Fin n → ℤ)
    (he : ∀ i ∈ rough n m, u i = v i) :
    ∃ z : ℤ, (lcmUpto m : ℚ) * (total u - total v) = z := by
  unfold total
  rw [← sum_sub_distrib, Finset.mul_sum]
  have term (i : Fin n) : ∃ z : ℤ, (lcmUpto m : ℚ) *
      ((u i : ℚ) / (i.val + 1) - (v i : ℚ) / (i.val + 1)) = z := by
    by_cases hd : i.val + 1 ∣ lcmUpto m
    · obtain ⟨q,hq⟩ := hd
      have hq' : (lcmUpto m : ℚ) = ((i.val : ℚ) + 1) * q := by exact_mod_cast hq
      refine ⟨(u i - v i) * q, ?_⟩
      rw [hq']
      push_cast
      field_simp
    · exact ⟨0, by rw [he i (by simp [rough, hd])]; simp⟩
  choose z hz using term
  exact ⟨∑ i, z i, by rw [Int.cast_sum]; exact sum_congr rfl fun i _ => hz i⟩

/-- Every cluster of diameter strictly less than the smooth mesh injects
into a ternary cube indexed by the exceptional denominators. -/
theorem local_packing {n m K : ℕ} (h : n < K * (m + 1))
    (X : Finset ℚ) (hs : ∀ x ∈ X, Signed n x)
    (hd : ∀ x ∈ X, ∀ y ∈ X, (lcmUpto m : ℚ) * |x - y| < 1) :
    X.card ≤ 3 ^ (primeCounting n * (K - 1)) := by
  choose u hu hx using (fun x : X => hs x x.property)
  let code : X → (↥(rough n m) → ↥({-1,0,1} : Finset ℤ)) :=
    fun x i => ⟨u x i, hu x i⟩
  have hinj : Function.Injective code := by
    intro x y he
    have hag (i : Fin n) (hi : i ∈ rough n m) : u x i = u y i :=
      congrArg Subtype.val (congrFun he ⟨i, hi⟩)
    obtain ⟨z,hz⟩ := grid (u x) (u y) hag
    have hp : (0 : ℚ) < lcmUpto m := by exact_mod_cast lcmUpto_pos m
    rw [hx, hx] at hz
    have hz0 : z = 0 := by
      by_contra hn
      have hz1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hn
      rw [← hz, abs_mul, abs_of_pos hp] at hz1
      exact (hd x x.property y y.property).not_ge hz1
    rw [hz0, Int.cast_zero] at hz
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne'))
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    show ({-1,0,1} : Finset ℤ).card = 3 by decide] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) (rough_card _ _ _ h))

private theorem mesh_le (m : ℕ) : (lcmUpto m : ℚ) ≤ 2 ^ (16*m) := by
  have hp := lcmUpto_pos m
  have h : (lcmUpto m : ℝ) ≤ 2 ^ (16*m) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [← Chebyshev.psi_eq_log_lcmUpto, Real.log_pow]
    refine (Chebyshev.psi_le_const_mul_self (by positivity)).trans ?_
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    push_cast
    have hc : Real.log 4 + 4 ≤ 16 * Real.log 2 := by norm_num at h2; linarith
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]
  exact_mod_cast h

private theorem sparse_primes :
    ∀ᶠ n : ℕ in atTop, 256 * primeCounting n ≤ n := by
  have ha := Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)
  have hb := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    (eventually_ge_atTop (1024 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, hb] with n hn hlog
  change 1024 ≤ Real.log (n : ℝ) at hlog
  rw [Nat.floor_natCast] at hn
  have ht := (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mp hn
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have : 256 * (primeCounting n : ℝ) ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (primeCounting n)),
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast this

/-- If every point of the progression were covered, the covering points
would be distinct and would violate the local packing bound. -/
theorem hole {n m K Q : ℕ} (h : n < K * (m + 1))
    (hQ : Q = 3 ^ (primeCounting n * (K - 1)))
    {r : ℚ} (hr : 0 < r) (hsmall : 5 * Q * r * (lcmUpto m : ℚ) < 1) (t : ℚ) :
    ∃ z : ℚ, t ≤ z ∧ z ≤ t + 3 * Q * r ∧ ∀ x : ℚ, Signed n x → r < |x - z| := by
  have hq : (1 : ℚ) ≤ Q := by
    exact_mod_cast (show 1 ≤ Q by rw [hQ]; exact Nat.one_le_pow _ _ (by decide))
  by_contra! hbad
  have hit (i : Fin (Q+1)) :
      ∃ x : ℚ, Signed n x ∧ |x - (t + 3 * (i.val : ℚ) * r)| ≤ r := by
    have hi : (i.val : ℚ) ≤ Q := by exact_mod_cast (show i.val ≤ Q by omega)
    exact hbad _ (by nlinarith) (by nlinarith)
  choose x hx hd using hit
  have hinc : StrictMono x := by
    intro i j hij
    have hgap : (i.val : ℚ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    nlinarith [(abs_le.mp (hd i)).2, (abs_le.mp (hd j)).1]
  have hb (i : Fin (Q+1)) : t - r ≤ x i ∧ x i ≤ t + 3 * Q * r + r := by
    have hi : (i.val : ℚ) ≤ Q := by exact_mod_cast (show i.val ≤ Q by omega)
    have ⟨hl,hu⟩ := abs_le.mp (hd i)
    constructor <;> nlinarith
  have hcard := local_packing h (univ.image x)
    (by intro a ha; obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact hx i)
    (by
      intro a ha b hb'
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb'
      have hdist : |x i - x j| ≤ 5 * Q * r := by
        rw [abs_le]
        constructor <;> nlinarith [(hb i).1, (hb i).2, (hb j).1, (hb j).2]
      rw [mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdist (by positivity)) hsmall)
  rw [card_image_of_injective _ hinc.injective, Finset.card_univ, Fintype.card_fin, ← hQ] at hcard
  omega

/-- Even for a freely chosen centre at each length, a uniform net at
scale c/2^n fails on a window whose length is only a subexponential
multiple of that scale. This does not exclude hitting the centre itself. -/
theorem no_local_net (c : ℚ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℚ, ∃ z : ℚ,
      t ≤ z ∧ z ≤ t + 3 * (3 : ℚ) ^ (primeCounting n * 31) * (c / 2^n) ∧
      z < t + 1 / 2^(n/2) ∧
      ∀ x : ℚ, Signed n x → c / 2^n < |x - z| := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (5*c) (by norm_num : (1:ℚ) < 2)
  filter_upwards [sparse_primes, eventually_ge_atTop (4*k)] with n hp hn
  let Q : ℕ := 3 ^ (primeCounting n * 31)
  have hQ : (Q : ℚ) ≤ 2 ^ (n / 4) := by
    have hu : Q ≤ 2 ^ (n / 4) := calc
      _ ≤ (2 ^ 2) ^ (primeCounting n * 31) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hu
  have hh : (lcmUpto (n / 32) : ℚ) ≤ 2 ^ (n / 2) :=
    (mesh_le _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hc' : 5 * c < 2 ^ (n/4) := hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr : 0 < c / 2^n := by positivity
  have hscale : 5 * Q * (c / 2^n) * 2^(n/2) < 1 := by
    rw [show 5 * Q * (c / 2^n) * 2^(n/2) = 5 * c * Q * 2^(n/2) / 2^n by ring,
      div_lt_iff₀ (by positivity), one_mul]
    have hpos : 0 < (Q : ℚ) := by unfold Q; positivity
    calc
      5*c*Q*2^(n/2) < 2^(n/4) * 2^(n/4) * 2^(n/2) :=
        mul_lt_mul_of_pos_right
          ((mul_lt_mul_of_pos_right hc' hpos).trans_le
            (mul_le_mul_of_nonneg_left hQ (by positivity))) (by positivity)
      _ ≤ (2:ℚ)^n := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  intro t
  obtain ⟨z,hl,hu,hz⟩ := hole (n := n) (m := n / 32) (K := 32) (Q := Q)
    (by omega) rfl hr ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt hscale) t
  have hwidth : 3 * Q * (c / 2^n) < 1 / 2^(n/2) := by
    rw [lt_div_iff₀ (by positivity)]
    exact lt_of_le_of_lt (by gcongr; norm_num) hscale
  refine ⟨z,hl,?_,hu.trans_lt (add_lt_add_right hwidth _),hz⟩
  simpa [Q] using hu

/-! The half-lcm quotient sees at most one nonzero coordinate at each
of its prime factors. We use only divisibility and work in ZMod, so no
primality tests or asymptotic prime estimates enter the reduction. -/

def D (n : ℕ) := lcmUpto n / lcmUpto (n / 2)
def weight {n : ℕ} (i : Fin n) := lcmUpto n / (i.val + 1)

private theorem divL {n d : ℕ} (hp : 0 < d) (hd : d ≤ n) : d ∣ lcmUpto n :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hp, hd⟩)

private theorem mul_D (n : ℕ) : lcmUpto (n / 2) * D n = lcmUpto n :=
  Nat.mul_div_cancel' (show lcmUpto (n / 2) ∣ lcmUpto n from
    lcm_mono (Icc_subset_Icc_right (Nat.div_le_self n 2)))

private theorem w_eq {n : ℕ} (i : Fin n) : (i.val + 1) * weight i = lcmUpto n :=
  Nat.mul_div_cancel' (divL (by omega) (by omega))

private theorem gcd_half {n i j : ℕ} (hi : 0 < i) (hi' : i ≤ n)
    (hj : 0 < j) (hj' : j ≤ n) (hne : i ≠ j) : Nat.gcd i j ≤ n / 2 := by
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left i j
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right i j
  by_contra! h
  have aux (k : ℕ) (hk : 0 < Nat.gcd i j * k) (hu : Nat.gcd i j * k ≤ n) : k = 1 := by
    have hk' : 0 < k := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hk; omega)
    by_contra hne'
    have hh := Nat.mul_le_mul_left (Nat.gcd i j) (show 2 ≤ k by omega)
    omega
  have ha' := aux a (ha ▸ hi) (ha ▸ hi')
  have hb' := aux b (hb ▸ hj) (hb ▸ hj')
  rw [ha', mul_one] at ha
  rw [hb', mul_one] at hb
  exact hne (ha.trans hb.symm)

private theorem offdiag {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    (weight i : ZMod (D n)) * weight j = 0 := by
  have hi := divL (n := n) (d := i.val + 1) (by omega) (by omega)
  have hj := divL (n := n) (d := j.val + 1) (by omega) (by omega)
  have hg := divL (n := n/2) (d := Nat.gcd (i.val+1) (j.val+1))
    (Nat.gcd_pos_of_pos_left _ (by omega))
    (gcd_half (by omega) (by omega) (by omega) (by omega) (by omega))
  have hg' := Nat.mul_dvd_mul hg (Nat.lcm_dvd hi hj)
  rw [Nat.gcd_mul_lcm] at hg'
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  apply Nat.dvd_of_mul_dvd_mul_left (lcmUpto_pos (n/2))
  rw [mul_D]
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < (i.val+1)*(j.val+1) by positivity)
  rw [show (i.val+1)*(j.val+1)*(lcmUpto (n/2)*(weight i * weight j)) =
      (lcmUpto (n/2) * lcmUpto n) * lcmUpto n by
        calc
          _ = lcmUpto (n/2) * ((i.val+1)*weight i) * ((j.val+1)*weight j) := by ring
          _ = _ := by rw [w_eq, w_eq]]
  exact Nat.mul_dvd_mul hg' (dvd_refl _)

def numerator {n : ℕ} (u : Fin n → ℤ) := ∑ i, u i * (weight i : ℤ)
def squareSum (n : ℕ) := ∑ i : Fin n, weight i ^ 2

theorem clear_denominators {n : ℕ} (u : Fin n → ℤ) :
    (numerator u : ℚ) = (lcmUpto n : ℚ) * total u := by
  unfold numerator total
  rw [Int.cast_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : ((i.val : ℚ)+1)*weight i = lcmUpto n := by exact_mod_cast w_eq i
  rw [Int.cast_mul, Int.cast_natCast, ← hi]
  field_simp

private theorem component {n : ℕ} (u : Fin n → ℤ) (i : Fin n) :
    (numerator u : ZMod (D n)) * weight i = (u i : ZMod (D n)) * (weight i : ZMod (D n))^2 := by
  unfold numerator
  rw [Int.cast_sum, Finset.sum_mul, sum_eq_single i]
  · push_cast
    ring
  · intro j _ hne
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc, offdiag hne, mul_zero]
  · simp

theorem cubic {n : ℕ} (u : Fin n → ℤ) (hu : ∀ i, u i ∈ ({-1,0,1} : Finset ℤ)) :
    (D n : ℤ) ∣ numerator u * ((numerator u)^2 - squareSum n) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  let A := (numerator u : ZMod (D n))
  have he : A = ∑ i, (u i : ZMod (D n)) * weight i := by
    unfold A numerator
    push_cast
    rfl
  change A * (A^2 - ↑(squareSum n)) = 0
  rw [mul_sub, sub_eq_zero, squareSum, Nat.cast_sum, Finset.mul_sum]
  nth_rw 1 [he]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h : A * weight i = (u i : ZMod (D n)) * (weight i : ZMod (D n))^2 := component u i
  have h3 : (u i : ZMod (D n))^3 = u i := by
    have hm := hu i
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with hm|hm|hm <;> rw [hm] <;> norm_num
  rw [Nat.cast_pow]
  calc
    _ = (u i : ZMod (D n)) * (A * weight i) * A := by ring
    _ = (u i : ZMod (D n))^2 * (A * weight i) * weight i := by
      nth_rw 1 [h]
      ring
    _ = (u i : ZMod (D n))^3 * (weight i : ZMod (D n))^3 := by rw [h]; ring
    _ = A * (weight i : ZMod (D n))^2 := by
      rw [h3]
      linear_combination -(weight i : ZMod (D n)) * h

/-- A necessary test for the *absolute* scaled numerator. -/
def Root (n : ℕ) (a : ℤ) : Prop :=
  0 < a ∧ (D n : ℤ) ∣ a * (a^2 - squareSum n)

theorem root_of_signed {n : ℕ} {x : ℚ} (hs : Signed n x) (hx : |x| ≠ 0) :
    ∃ a : ℤ, Root n a ∧ (a : ℚ) = (lcmUpto n : ℚ) * |x| := by
  obtain ⟨u,hu,rfl⟩ := hs
  have hp : (0 : ℚ) < lcmUpto n := by exact_mod_cast lcmUpto_pos _
  have he : (↑|numerator u| : ℚ) = (lcmUpto n : ℚ) * |total u| := by
    rw [Int.cast_abs, clear_denominators, abs_mul, abs_of_pos hp]
  refine ⟨|numerator u|, ⟨?_, ?_⟩, he⟩
  · have hpos : (0 : ℚ) < ↑|numerator u| := he.symm ▸ mul_pos hp
      (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx))
    exact_mod_cast hpos
  · rw [sq_abs]
    rcases le_total 0 (numerator u) with h|h
    · rw [abs_of_nonneg h]
      exact cubic u hu
    · rw [abs_of_nonpos h, neg_mul, dvd_neg]
      exact cubic u hu

/-- Sufficient test for the second question. Only a single deterministic
residue is left to exclude, without any quantification over signs. -/
theorem strict_of_no_unit (ht : ∀ᶠ n : ℕ in atTop, ¬ (D n : ℤ) ∣ 1 - (squareSum n : ℤ)) :
    ∀ᶠ n in atTop, ∀ δ : (Fin n) → ℚ, δ '' Set.univ ⊆ {-1,0,1} →
    letI lhs := |∑ k, ((δ k : ℚ) / (k + 1))|
    lhs ≠ 0 → lhs > 1 / (Icc 1 n).lcm id := by
  filter_upwards [ht] with n hn
  intro δ hd hne
  rw [Set.image_univ] at hd
  obtain ⟨a,⟨ha,hdiv⟩,he⟩ := root_of_signed (of_range δ hd) hne
  have ha1 : a ≠ 1 := by
    intro heq
    subst a
    exact hn (by simpa using hdiv)
  have hp : (0 : ℚ) < lcmUpto n := by exact_mod_cast lcmUpto_pos _
  rw [gt_iff_lt, ← show lcmUpto n = (Icc 1 n).lcm id from rfl,
    div_lt_iff₀ hp, mul_comm, ← he]
  exact_mod_cast (show (1 : ℤ) < a by omega)

/-- A sufficient criterion for a negative answer to the first question.
The roots are necessary candidates only, with no realizability assumption. -/
theorem refute_of_cubic (ht : ∀ c : ℝ, 0 < c → ∃ n : ℕ, 1 ≤ n ∧
    ∀ a : ℤ, Root n a → c * lcmUpto n ≤ (a : ℝ) * 2^n) :
    ¬ (∃ c > 0, ∀ n ≥ 1, ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      letI lhs : ℝ := |∑ k, (δ k) / (k + 1)|
      0 < lhs ∧ lhs < c / 2^n) := by
  rintro ⟨c,hc,h⟩
  obtain ⟨n,hn,htest⟩ := ht c hc
  obtain ⟨δ,hd,hpos,hlt⟩ := h n hn
  let x : ℚ := ∑ k, δ k / (k + 1)
  have he : ((|x| : ℚ) : ℝ) = |∑ k, (δ k : ℝ) / ((k.val : ℝ) + 1)| := by
    simp [x]
  have hx : (0 : ℝ) < ↑|x| := by rw [he]; exact hpos
  have hx' : ((|x| : ℚ) : ℝ) < c / 2^n := by rw [he]; exact hlt
  obtain ⟨a,ha,hae⟩ := root_of_signed (of_range δ hd)
    (show |x| ≠ 0 from (show 0 < |x| by exact_mod_cast hx).ne')
  have hae' : (a : ℝ) = (lcmUpto n : ℝ) * ((|x| : ℚ) : ℝ) := by
    change (a : ℚ) = (lcmUpto n : ℚ) * |x| at hae
    exact_mod_cast hae
  have hL : (0 : ℝ) < lcmUpto n := by exact_mod_cast lcmUpto_pos _
  have bad := htest a ha
  rw [hae', mul_assoc, mul_comm c] at bad
  exact bad.not_gt (mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp hx') hL)

/-- The jump in each prime exponent across a factor of two is at most one. -/
theorem squarefree_D (n : ℕ) : Squarefree (D n) := by
  have hd : D n ≠ 0 := by
    intro hz
    have := mul_D n
    rw [hz, mul_zero] at this
    exact lcmUpto_ne_zero n this.symm
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hbad
  have hm := Nat.factorization_mul (lcmUpto_ne_zero (n / 2)) hd
  rw [mul_D] at hm
  have he := DFunLike.congr_fun hm p
  rw [Finsupp.add_apply, factorization_lcmUpto _ hp, factorization_lcmUpto _ hp] at he
  rw [← sq, hp.pow_dvd_iff_le_factorization hd] at hbad
  by_cases hn : n = 0
  · subst n
    simp at he
    omega
  have hb : n < p ^ (Nat.log p (n / 2) + 1 + 1) := by
    have hlt := Nat.lt_pow_succ_log_self hp.one_lt (n / 2)
    change n / 2 < p ^ (Nat.log p (n / 2) + 1) at hlt
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p ^ (Nat.log p (n / 2) + 1)) hp.two_le
    omega
  have := Nat.log_lt_of_lt_pow hn hb
  omega

/-- Cancel common factors *before* estimating the size of the ratio.
In particular for A = ga, B = gb the right side is ga b (a² − b²). -/
theorem ratio {n : ℕ} {A B a b : ℤ} (hA : Root n A) (hB : Root n B)
    (he : b * A = a * B) : (D n : ℤ) ∣ A * b * (a^2 - b^2) := by
  have hu : (D n : ℤ) ∣ A * b * (A^2 - B^2) := by
    have h₁ := dvd_mul_of_dvd_right hA.2 b
    have h₂ := dvd_mul_of_dvd_right hB.2 a
    convert dvd_sub h₁ h₂ using 1
    linear_combination ((squareSum n : ℤ) - B^2) * he
  have hsq : Squarefree (D n : ℤ) := Int.squarefree_natCast.mpr (squarefree_D n)
  apply (hsq.dvd_pow_iff_dvd (show (3:ℕ) ≠ 0 by decide)).mp
  have hid : (A * b * (a^2 - b^2))^3 = A*b*(A^2-B^2) * (a^2*b^2*(a^2-b^2)^2) := by
    linear_combination -A*b^3*(a^2-b^2)^2*(b*A+a*B)*he
  rw [hid]
  exact dvd_mul_of_dvd_left hu _

theorem ratio_integral {n : ℕ} {x y : ℚ} (hs : Signed n x) (ht : Signed n y)
    (hx : |x| ≠ 0) (hy : |y| ≠ 0) (a b : ℤ) (he : (b : ℚ)*|x| = (a : ℚ)*|y|) :
    ∃ z : ℤ, (lcmUpto (n/2) : ℚ) * |x| * b * ((a : ℚ)^2 - (b : ℚ)^2) = z := by
  obtain ⟨A,hA,hx'⟩ := root_of_signed hs hx
  obtain ⟨B,hB,hy'⟩ := root_of_signed ht hy
  have he' : b*A = a*B := by
    have : (b : ℚ)*A = (a : ℚ)*B := by
      rw [hx', hy']
      linear_combination (lcmUpto n : ℚ) * he
    exact_mod_cast this
  obtain ⟨z,hz⟩ := ratio hA hB he'
  have hz' : (A:ℚ)*b*((a:ℚ)^2-(b:ℚ)^2) = D n * (z:ℚ) := by exact_mod_cast hz
  have hL : (lcmUpto (n/2) : ℚ)*D n = lcmUpto n := by exact_mod_cast mul_D n
  rw [hx', ← hL] at hz'
  have hd : (D n : ℚ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hL
    exact lcmUpto_ne_zero n (by exact_mod_cast hL.symm)
  exact ⟨z, mul_left_cancel₀ hd (by linear_combination hz')⟩

/-! Calibration against the known small cases. -/

theorem root_21 : Root 21 874 := by unfold Root; decide +kernel
theorem root_26 : Root 26 385 := by unfold Root; decide +kernel

theorem spurious_root : ¬ Signed 26 ((385 : ℚ) / lcmUpto 26) := by
  rintro ⟨u,hu,he⟩
  have heq : numerator u = 385 := by
    have hh := clear_denominators u
    rw [he, mul_div_cancel₀ _ (show (lcmUpto 26 : ℚ) ≠ 0 by exact_mod_cast lcmUpto_ne_zero 26)] at hh
    exact_mod_cast hh
  have hsub : ({12,25} : Finset (Fin 26)) ⊆ univ := subset_univ _
  have hz : ∀ i : Fin 26, i ∉ ({12,25} : Finset (Fin 26)) → 13 ∣ weight i := by
    decide +kernel
  have hsum : (∑ i ∈ ({12,25} : Finset (Fin 26)), (u i : ZMod 13) * weight i) =
      (385 : ZMod 13) := by
    have hm := congrArg (fun z : ℤ => (z : ZMod 13)) heq
    unfold numerator at hm
    push_cast at hm
    rw [← hm]
    apply sum_subset hsub
    intro i _ hi
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hz i hi), mul_zero]
  have hw : ∀ a ∈ ({-1,0,1} : Finset ℤ), ∀ b ∈ ({-1,0,1} : Finset ℤ),
      (a : ZMod 13) * weight (12 : Fin 26) + (b : ZMod 13) * weight (25 : Fin 26) ≠ 385 := by
    decide +kernel
  exact hw _ (hu 12) _ (hu 25) (by rwa [sum_insert (by decide), sum_singleton] at hsum)

theorem attained_21 : Signed 21 ((874 : ℚ) / lcmUpto 21) := by
  let u : Fin 21 → ℤ := ![1,-1,-1,0,-1,-1,1,-1,0,-1,1,1,-1,1,1,0,-1,1,0,1,0]
  have hu : ∀ i, u i ∈ ({-1,0,1} : Finset ℤ) := by unfold u; decide +kernel
  have he : numerator u = 874 := by unfold u; decide +kernel
  refine ⟨u,hu,?_⟩
  apply (eq_div_iff (by exact_mod_cast lcmUpto_ne_zero 21)).mpr
  rw [mul_comm, ← clear_denominators, he]
  norm_num

set_option maxRecDepth 4096 in
theorem minimum_21 {x : ℚ} (hs : Signed 21 x) (hx : |x| ≠ 0) :
    (874 : ℚ) / lcmUpto 21 ≤ |x| := by
  have hD : D 21 = 92378 := by decide +kernel
  have hC : squareSum 21 = 86622763864042805 := by decide +kernel
  have test : ∀ i : Fin 874, (0 : ℤ) < i.val →
      ¬ (92378 : ℤ) ∣ i.val * ((i.val : ℤ)^2 - 86622763864042805) := by decide +kernel
  obtain ⟨a,⟨ha,hd⟩,he⟩ := root_of_signed hs hx
  have hp : (0 : ℚ) < lcmUpto 21 := by exact_mod_cast lcmUpto_pos _
  rw [div_le_iff₀ hp, mul_comm, ← he]
  suffices (874 : ℤ) ≤ a by exact_mod_cast this
  by_contra! h
  have hi := test ⟨a.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg ha.le] at hi
  rw [hD, hC] at hd
  exact hi ha (by exact_mod_cast hd)

theorem constant_barrier (c : ℝ)
    (h : ∀ n ≥ 1, ∃ δ : Fin n → ℚ,
      Set.range δ ⊆ {-1, 0, 1} ∧
      letI lhs : ℝ := |∑ k, (δ k) / (k + 1)|
      0 < lhs ∧ lhs < c / 2^n) :
    (1832910848 : ℝ) / 232792560 < c := by
  obtain ⟨δ,hd,hpos,hlt⟩ := h 21 (by decide)
  let x : ℚ := ∑ k, δ k / (k + 1)
  have he : ((|x| : ℚ) : ℝ) = |∑ k, (δ k : ℝ) / ((k.val : ℝ) + 1)| := by
    simp [x]
  have hx : (0 : ℝ) < ↑|x| := by rw [he]; exact hpos
  have hx' : ((|x| : ℚ) : ℝ) < c / 2^21 := by rw [he]; exact hlt
  have hm : (874 : ℚ) / lcmUpto 21 ≤ |x| :=
    minimum_21 (of_range δ hd) (show |x| ≠ 0 from (show 0 < |x| by exact_mod_cast hx).ne')
  rw [show lcmUpto 21 = 232792560 by decide +kernel] at hm
  have hu : (((874 : ℚ) / 232792560 : ℚ) : ℝ) ≤ ((|x| : ℚ) : ℝ) :=
    Rat.cast_le.mpr hm
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hu
  linarith

end Local317
