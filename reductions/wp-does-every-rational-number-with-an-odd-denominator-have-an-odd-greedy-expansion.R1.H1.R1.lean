import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1

-- Reduction wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.R1 of step wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1
-- Credit: @git-xuan

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1
theorem step_ratio {a b d r : ℕ} (ha : 0<a) (hb : 0<b) (hd : Odd d)
    (eq : a*d=b+r) (small : r<2*a) :
    (fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)) ((a:ℚ)/b)=(r:ℚ)/(b*d : ℕ) := by
  obtain ⟨w,hw⟩ := hd
  have dp : 0<d := by omega
  have least : IsLeast {z : ℕ | Odd z ∧ 1/(z:ℚ)≤(a:ℚ)/b} d := by
    constructor
    · refine ⟨⟨w,hw⟩,?_⟩
      apply (div_le_div_iff₀ (by exact_mod_cast dp) (by exact_mod_cast hb)).mpr
      have : b≤a*d := by omega
      simpa using (show (b:ℚ)≤a*d by exact_mod_cast this)
    · intro z hz
      obtain ⟨⟨v,hv⟩,le⟩ := hz
      have zp : 0<z := by omega
      have h := (div_le_div_iff₀ (by exact_mod_cast zp) (by exact_mod_cast hb)).mp le
      have bz : b≤a*z := by exact_mod_cast (show (b:ℚ)≤a*z by simpa using h)
      by_contra! lt
      have gap : z+2≤d := by omega
      have mul := Nat.mul_le_mul_left a gap
      rw [Nat.mul_add] at mul; omega
  dsimp only
  rw [least.csInf_eq]
  push_cast
  have E : (a:ℚ)*d=b+r := by exact_mod_cast eq
  field_simp
  nlinarith

/-- Certificate for one update without expanding the true denominator. -/
theorem lift {a b r M z d0 : ℕ} (ha : 0<a) (hb : 0<b) (hm : 0<M)
    (em : Even M) (cong : b%(a*M)=z) (dodd : Odd d0) (eq : a*d0=z+r)
    (small : r<2*a) :
    ∃ B : ℕ, 0<B ∧ B%M=(z*d0)%M ∧ (fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)) ((a:ℚ)/b)=(r:ℚ)/B := by
  let t := b/(a*M)
  have eb : z+(a*M)*t=b := by simpa [t,cong] using Nat.mod_add_div b (a*M)
  let d := d0+M*t
  have odd : Odd d := dodd.add_even (em.mul_right t)
  have dp : 0<d := by obtain ⟨w,h⟩ := odd; omega
  have ed : a*d=b+r := by dsimp [d]; rw [Nat.mul_add,eq,←eb]; ring
  refine ⟨b*d,Nat.mul_pos hb dp,?_,step_ratio ha hb odd ed small⟩
  rw [←eb]; dsimp [d]
  simp [Nat.add_mod,Nat.mul_mod, Nat.mod_mod]

theorem back {x y : ℚ} {k : ℕ} (e : (fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)) x=y) (h : (((fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ))^[k]) y).num.natAbs<2) :
    (((fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ))^[k+1]) x).num.natAbs<2 := by
  dsimp only at e; rw [Function.iterate_succ_apply,e]; exact h

theorem unit_end {b : ℕ} (hb : 0<b) : ((1:ℚ)/b).num.natAbs<2 := by
  rw [one_div,Rat.num_inv]
  simp [Rat.den_natCast,Int.sign_eq_one_of_pos (show (0:ℤ)<b by exact_mod_cast hb)]


theorem cert_sound (cert : ℕ → ℕ → ℕ → ℕ → Bool)
    (init : ∀ a M z, cert 0 a M z=decide (a=1))
    (next' : ∀ f a M z, cert (f+1) a M z =
      if a=1 then true else
      let r := (3*a-z%(2*a))%(2*a)
      let d := (z+r)/a
      let g := r.gcd (z*d)
      let m := M/(a*g)
      if 0<a ∧ 0<g ∧ 0< m ∧ M=a*(g*m) ∧ (g*m)%2=0 ∧ d%2=1 ∧ a*d=z+r ∧ r<2*a then
        cert f (r/g) m (z*d/g%m)
      else false)
    {f a M z b : ℕ} (hb : 0<b) (hz : b%M=z) (ok : cert f a M z=true) :
    ∃ k≤f, (((fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ))^[k]) ((a:ℚ)/b)).num.natAbs<2 := by
  induction f generalizing a M z b with
  | zero =>
    have e : a=1 := by simpa only [init,decide_eq_true_eq] using ok
    subst a; exact ⟨0,by decide,by simpa using unit_end hb⟩
  | succ f ih =>
    by_cases ea : a=1
    · subst a; exact ⟨0,Nat.zero_le _,by simpa using unit_end hb⟩
    let r := (3*a-z%(2*a))%(2*a)
    let d := (z+r)/a
    let g := r.gcd (z*d)
    let m := M/(a*g)
    simp only [next',if_neg ea] at ok
    split at ok
    next test =>
      change 0<a ∧ 0<g ∧ 0< m ∧ M=a*(g*m) ∧ (g*m)%2=0 ∧ d%2=1 ∧ a*d=z+r ∧ r<2*a at test
      obtain ⟨ap,gp,mp,fac,even,odd,eq,small⟩ := test
      have cg : b%(a*(g*m))=z := by rwa [←fac]
      obtain ⟨B,Bp,cong,val⟩ := lift ap hb (Nat.mul_pos gp mp) (Nat.even_iff.mpr even) cg
        (Nat.odd_iff.mpr odd) eq small
      have gd : g∣z*d := Nat.gcd_dvd_right _ _
      have div : g∣B := by
        apply Nat.dvd_of_mod_eq_zero
        have h := congrArg (fun x : ℕ => x%g) cong
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right g m),Nat.mod_eq_zero_of_dvd gd] using h
      have cq : B/g%m=z*d/g%m := by
        rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,cong]
      have Q : B/g*g=B := Nat.div_mul_cancel div
      have R : r/g*g=r := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have bp : 0<B/g := Nat.pos_of_ne_zero fun h => Bp.ne' (by rw [←Q,h,zero_mul])
      have E : (r:ℚ)/B=(r/g:ℕ)/(B/g:ℕ) := by
        have rq : ((r/g:ℕ):ℚ)*g=r := by exact_mod_cast R
        have bq : ((B/g:ℕ):ℚ)*g=B := by exact_mod_cast Q
        apply (div_eq_div_iff (by exact_mod_cast Bp.ne') (by exact_mod_cast bp.ne')).mpr
        linear_combination ((B/g:ℕ):ℚ)*(-rq)+((r/g:ℕ):ℚ)*bq
      obtain ⟨k,hk,h⟩ := ih bp cq ok
      exact ⟨k+1,by omega,back (val.trans E) h⟩
    next => contradiction


/-- Integer arithmetic certificate tests for 20,160 residue representatives. -/
def H1 : Prop :=
  let cert : ℕ → ℕ → ℕ → ℕ → Bool := fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun a _ _ => decide (a=1))
    (fun _ prev a M z =>
      if a=1 then true else
      let r := (3*a-z%(2*a))%(2*a)
      let d := (z+r)/a
      let g := r.gcd (z*d)
      let m := M/(a*g)
      if 0<a ∧ 0<g ∧ 0< m ∧ M=a*(g*m) ∧ (g*m)%2=0 ∧ d%2=1 ∧ a*d=z+r ∧ r<2*a then
        prev (r/g) m (z*d/g%m)
      else false) fuel
  ∀ z : ℕ, z<20160 → Odd z → z%1260 ∉ [43,71,143,223,251,323,439,503,619,691,719,799,871,899,943,971,979,1051,1079,1123,1151,1223,1231,1259] → cert 7 2 20160 z=true

/-- A remaining starting class eventually reaches a unit numerator or returns to a certified class. -/
def H2 : Prop :=
  let F := (fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ))
  ∀ b : ℕ, 0<b → Odd b → b%1260 ∈ [43,71,143,223,251,323,439,503,619,691,719,799,871,899,943,971,979,1051,1079,1123,1151,1223,1231,1259] →
    ∃ j : ℕ, 0<j ∧ ((((F^[j]) ((2:ℚ)/b)).num.natAbs<2) ∨
      ∃ c : ℕ, 0<c ∧ Odd c ∧ c%1260 ∉ [43,71,143,223,251,323,439,503,619,691,719,799,871,899,943,971,979,1051,1079,1123,1151,1223,1231,1259] ∧ (F^[j]) ((2:ℚ)/b)=(2:ℚ)/c)

theorem main : H1 → H2 → OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1.H1 := by
  intro finite hit
  let F := (fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ))
  let bad : List ℕ := [43,71,143,223,251,323,439,503,619,691,719,799,871,899,943,971,979,1051,1079,1123,1151,1223,1231,1259]
  let C : ℕ → ℕ → ℕ → ℕ → Bool := fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun a _ _ => decide (a=1))
    (fun _ prev a M z =>
      if a=1 then true else
      let r := (3*a-z%(2*a))%(2*a)
      let d := (z+r)/a
      let g := r.gcd (z*d)
      let m := M/(a*g)
      if 0<a ∧ 0<g ∧ 0< m ∧ M=a*(g*m) ∧ (g*m)%2=0 ∧ d%2=1 ∧ a*d=z+r ∧ r<2*a then
        prev (r/g) m (z*d/g%m)
      else false) fuel
  change ∀ z : ℕ, z<20160 → Odd z → z%1260 ∉ bad → C 7 2 20160 z=true at finite
  have easy {b : ℕ} (p : 0<b) (o : Odd b) (e : b%1260 ∉ bad) :
      ∃ k : ℕ, ((F^[k]) ((2:ℚ)/b)).num.natAbs<2 := by
    let z := b%20160
    have parity : Odd z := Nat.odd_iff.mpr (by dsimp [z]; rw [Nat.mod_mod_of_dvd _ (by decide : 2∣20160)]; exact Nat.odd_iff.mp o)
    have notbad : z%1260 ∉ bad := by dsimp [z]; rwa [Nat.mod_mod_of_dvd _ (by decide : 1260∣20160)]
    have ok := finite z (Nat.mod_lt _ (by decide)) parity notbad
    obtain ⟨k,_,hk⟩ := cert_sound C (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (f:=7) (a:=2) (M:=20160) (z:=z) (b:=b) p rfl ok
    exact ⟨k,hk⟩
  have solve {b : ℕ} (p : 0<b) (o : Odd b) : ∃ k : ℕ, ((F^[k]) ((2:ℚ)/b)).num.natAbs<2 := by
    by_cases hard : b%1260 ∈ bad
    · obtain ⟨j,_,unit | ⟨c,pc,oc,hc,eq⟩⟩ := hit b p o hard
      · exact ⟨j,unit⟩
      · obtain ⟨k,hk⟩ := easy pc oc hc
        refine ⟨k+j,?_⟩
        rw [Function.iterate_add_apply]
        change ((F^[k]) ((F^[j]) ((2:ℚ)/b))).num.natAbs<2
        change (F^[j]) ((2:ℚ)/b)=(2:ℚ)/c at eq
        rwa [eq]
    · exact easy p o hard
  change ∀ x : ℚ, 0<x → x<1/3 → Odd x.den → x.num=2 → ∃ k : ℕ, ((F^[k]) x).num.natAbs<2
  intro x _ _ odd num
  have eq : x=(2:ℚ)/x.den := by
    calc
      _ = (x.num:ℚ)/x.den := (Rat.num_div_den x).symm
      _ = _ := by rw [num]; norm_num
  obtain ⟨k,hk⟩ := solve x.den_pos odd
  exact ⟨k,by change ((F^[k]) x).num.natAbs<2; rwa [eq]⟩
end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1
