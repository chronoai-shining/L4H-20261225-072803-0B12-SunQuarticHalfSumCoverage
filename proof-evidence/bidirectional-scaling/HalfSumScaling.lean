import Target
import Mathlib

namespace SunHalfSumScaling

def inflate : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | (x, y, z, w) => (2*x, 4*y, 4*z, w+2)

def shrink : (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | (x, y, z, w) => (x/2, y/4, z/4, w-2)

private theorem scale_iff (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :
    sunHalfSum (16*n) (inflate t) ↔ sunHalfSum n t := by
  rcases t with ⟨x, y, z, w⟩
  change 2*(16*n) = 2*(2*x)^4 + 2*(4*y)^2 + (4*z)^2 + 4^(w+2) ↔
    2*n = 2*x^4 + 2*y^2 + z^2 + 4^w
  rw [pow_add]
  have h :
      2*(2*x)^4 + 2*(4*y)^2 + (4*z)^2 + 4^w*4^2 =
        16*(2*x^4 + 2*y^2 + z^2 + 4^w) := by ring
  rw [h]
  omega

private theorem res_exponent (w : ℕ) :
    4 ^ w % 32 =
      if w = 0 then 1 else if w = 1 then 4 else if w = 2 then 16 else 0 := by
  by_cases h : w < 3
  · interval_cases w <;> decide
  · have eq : w = 3 + (w - 3) := by omega
    conv_lhs => rw [eq, pow_add]
    have hd : 32 ∣ (4 : ℕ) ^ 3 * 4 ^ (w - 3) := dvd_mul_of_dvd_left (by decide) _
    have h0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have h₀ : w ≠ 0 := by omega
    have h₁ : w ≠ 1 := by omega
    have h₂ : w ≠ 2 := by omega
    simpa only [h₀,h₁,h₂,ite_false] using h0

private theorem residues : ∀ a b c : Fin 32, ∀ j : Fin 4,
    (2*a.val^4 + 2*b.val^2 + c.val^2 + [1,4,16,0][j.val]) % 32 = 0 →
      a.val % 2 = 0 ∧ b.val % 4 = 0 ∧ c.val % 4 = 0 ∧ 2 ≤ j.val := by
  decide +kernel

theorem necessary {n x y z w : ℕ} (h : sunHalfSum (16*n) (x,y,z,w)) :
    x % 2 = 0 ∧ y % 4 = 0 ∧ z % 4 = 0 ∧ 2 ≤ w := by
  change 2*(16*n) = 2*x^4 + 2*y^2 + z^2 + 4^w at h
  have hdiv : (2*x^4 + 2*y^2 + z^2 + 4^w) % 32 = 0 := by rw [←h]; omega
  let i : Fin 4 := ⟨min w 3, by omega⟩
  have hp : [1,4,16,0][i.val] = 4^w % 32 := by
    rw [res_exponent]
    by_cases hw : w < 3
    · change [1, 4, 16, 0][min w 3] = _
      interval_cases w <;> decide
    · have hmin : min w 3 = 3 := Nat.min_eq_right (by omega)
      have h₀ : w ≠ 0 := by omega
      have h₁ : w ≠ 1 := by omega
      have h₂ : w ≠ 2 := by omega
      simp [i,hmin,h₀,h₁,h₂]
  have rc := residues ⟨x%32,by omega⟩ ⟨y%32,by omega⟩ ⟨z%32,by omega⟩ i
  change (2*(x%32)^4 + 2*(y%32)^2 + (z%32)^2 + [1,4,16,0][i.val]) % 32 = 0 → _ at rc
  have modEq := ((((Nat.mod_modEq x 32).pow 4).mul_left 2).add
    (((Nat.mod_modEq y 32).pow 2).mul_left 2)).add ((Nat.mod_modEq z 32).pow 2)
    |>.add (Nat.mod_modEq (4^w) 32)
  have data := rc (by rw [hp]; exact Eq.trans modEq hdiv)
  change (x%32)%2 = 0 ∧ (y%32)%4 = 0 ∧ (z%32)%4 = 0 ∧ 2 ≤ min w 3 at data
  omega

private theorem left_inverse (t : ℕ × ℕ × ℕ × ℕ) : shrink (inflate t) = t := by
  rcases t with ⟨x,y,z,w⟩
  simp only [shrink,inflate,Prod.mk.injEq]
  omega

private theorem right_inverse {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ}
    (h : sunHalfSum (16*n) t) : inflate (shrink t) = t := by
  rcases t with ⟨x,y,z,w⟩
  obtain ⟨hx,hy,hz,hw⟩ := necessary h
  simp only [shrink,inflate,Prod.mk.injEq]
  omega

/-- Scaling by sixteen gives a bijection, including the exponent coordinate. -/
def scaling_equiv (n : ℕ) :
    {t // sunHalfSum n t} ≃ {t // sunHalfSum (16*n) t} where
  toFun t := ⟨inflate t.val, (scale_iff n t.val).mpr t.property⟩
  invFun t := ⟨shrink t.val, (scale_iff n (shrink t.val)).mp (by
    rw [right_inverse t.property]
    exact t.property)⟩
  left_inv t := Subtype.ext (left_inverse t.val)
  right_inv t := Subtype.ext (right_inverse t.property)

theorem reduce_coverage :
    wishpool_target_prop ↔ ∀ n, 0 < n → n % 16 ≠ 0 → ∃ t, sunHalfSum n t := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h₀ : n % 16 = 0
      · have pos : 0 < n / 16 := by omega
        obtain ⟨t, ht⟩ := ih (n/16) (by omega) pos
        have he : n = 16 * (n/16) := by omega
        rw [he]
        exact ⟨inflate t, (scale_iff _ t).mpr ht⟩
      · exact h n hn h₀


def permitsResidue (i r : ℕ) : Prop :=
  if i = 0 then r % 4 ≠ 0
  else if i = 1 then 2 ≤ r
  else if i = 2 then r ≠ 6 ∧ r ≠ 7
  else r < 14

instance (i r : ℕ) : Decidable (permitsResidue i r) := by
  unfold permitsResidue
  infer_instance

private theorem exponentTable (w : ℕ) :
    [1,4,16,0][(min w 3)]'(Nat.lt_succ_of_le (Nat.min_le_right w 3)) = 4 ^ w % 32 := by
  rw [res_exponent]
  by_cases h : w < 3
  · interval_cases w <;> decide
  · have hmin : min w 3 = 3 := Nat.min_eq_right (by omega)
    have h0 : w ≠ 0 := by omega
    have h1 : w ≠ 1 := by omega
    have h2 : w ≠ 2 := by omega
    simp [hmin, h0, h1, h2]

private theorem reducedCoordinate (f : ℕ → ℕ) (d : ℕ) (hd : d ∣ 32)
    (hmod : ∀ x, f (x % 32) ≡ f x [MOD 32])
    (hfin : ∀ x : Fin 32, f (x.val % d) ≡ f x.val [MOD 32]) (x : ℕ) :
    f (x % d) ≡ f x [MOD 32] := by
  have hh := hfin ⟨x % 32, by omega⟩
  change f ((x % 32) % d) ≡ f (x % 32) [MOD 32] at hh
  rw [Nat.mod_mod_of_dvd x hd] at hh
  exact hh.trans (hmod x)

private theorem resX (x : ℕ) : 2*(x%2)^4 ≡ 2*x^4 [MOD 32] :=
  reducedCoordinate (fun t => 2*t^4) 2 (by decide)
    (fun t => ((Nat.mod_modEq t 32).pow 4).mul_left 2) (by decide +kernel) x

private theorem resY (y : ℕ) : 2*(y%8)^2 ≡ 2*y^2 [MOD 32] :=
  reducedCoordinate (fun t => 2*t^2) 8 (by decide)
    (fun t => ((Nat.mod_modEq t 32).pow 2).mul_left 2) (by decide +kernel) y

private theorem resZ (z : ℕ) : (z%16)^2 ≡ z^2 [MOD 32] :=
  reducedCoordinate (fun t => t^2) 16 (by decide)
    (fun t => (Nat.mod_modEq t 32).pow 2) (by decide +kernel) z

private theorem table32 : ∀ i : Fin 4, ∀ r : Fin 16,
    (∃ x : Fin 2, ∃ y : Fin 8, ∃ z : Fin 16,
      2*x.val^4 + 2*y.val^2 + z.val^2 + [1,4,16,0][i.val] ≡ 2*r.val [MOD 32]) ↔
      permitsResidue i.val r.val := by
  decide +kernel

/-- The least significant four bits of the input determine which exponent
classes are feasible for the doubled equation modulo 32. -/
theorem modulo_thirty_two_iff (n w : ℕ) :
    (∃ x y z : ℕ, 2*x^4 + 2*y^2 + z^2 + 4^w ≡ 2*n [MOD 32]) ↔
      permitsResidue (min w 3) (n%16) := by
  let i : Fin 4 := ⟨min w 3, by omega⟩
  let r : Fin 16 := ⟨n%16, by omega⟩
  have hn' : 2*r.val ≡ 2*n [MOD 32] := by
    change 2*(n%16) ≡ 2*n [MOD 32]
    exact (Nat.mod_modEq n 16).mul_left' 2
  have he : [1,4,16,0][i.val] ≡ 4^w [MOD 32] := by
    change [1,4,16,0][min w 3]'(Nat.lt_succ_of_le (Nat.min_le_right w 3)) ≡ 4^w [MOD 32]
    rw [exponentTable]
    exact Nat.mod_modEq _ _
  constructor
  · rintro ⟨x,y,z,h⟩
    apply (table32 i r).mp
    refine ⟨⟨x%2,by omega⟩, ⟨y%8,by omega⟩, ⟨z%16,by omega⟩, ?_⟩
    exact (((((resX x).add (resY y)).add (resZ z)).add he).trans h).trans hn'.symm
  · intro h
    obtain ⟨x,y,z,h⟩ := (table32 i r).mpr h
    exact ⟨x.val,y.val,z.val, (he.add_left _).symm.trans (h.trans hn')⟩

end SunHalfSumScaling

#print axioms SunHalfSumScaling.scaling_equiv
#print axioms SunHalfSumScaling.reduce_coverage
#print axioms SunHalfSumScaling.modulo_thirty_two_iff
