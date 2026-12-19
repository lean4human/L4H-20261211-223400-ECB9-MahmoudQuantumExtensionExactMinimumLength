import Target

open Finset
variable {F : Type} [Field F] {U : Type} [AddCommGroup U]
abbrev EL (F : Type) := F × F
abbrev EW (F : Type) (n : ℕ) := Fin n → EL F
noncomputable def ed (x y : EL F) := x.1*y.2-y.1*x.2
noncomputable def eMat (a b c d : F) (x : EL F) : EL F := (a*x.1+b*x.2,c*x.1+d*x.2)
noncomputable def ek (A B : U →+ EL F) := ∀ x, A x = 0 ↔ B x = 0
noncomputable def fit (A B : U →+ EL F) :=
  ∃ a b c d : F, a*d-b*c = 1 ∧ ∀ x, B x = eMat a b c d (A x)

lemma ed_map (a b c d : F) (h : a*d-b*c = 1) (x y : EL F) :
    ed (eMat a b c d x) (eMat a b c d y) = ed x y := by
  simp only [ed, eMat]
  linear_combination (x.1*y.2-y.1*x.2)*h

lemma ed_comp {u v u' v' : EL F} (h : ed u v ≠ 0) (e : ed u v = ed u' v') :
    ∃ a b c d : F, a*d-b*c = 1 ∧ ∀ x : EL F,
      eMat a b c d x =
        (ed x v / ed u v) • u' + (ed u x / ed u v) • v' := by
  refine ⟨(u'.1*v.2-v'.1*u.2)/ed u v, (v'.1*u.1-u'.1*v.1)/ed u v,
          (u'.2*v.2-v'.2*u.2)/ed u v, (v'.2*u.1-u'.2*v.1)/ed u v, ?_, ?_⟩
  · field_simp
    unfold ed at *
    linear_combination -(u.1*v.2-v.1*u.2)*e
  · intro x
    ext <;> simp only [eMat, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      <;> field_simp <;> unfold ed <;> ring

lemma ed_expand {u v : EL F} (h : ed u v ≠ 0) (x : EL F) :
    (ed x v / ed u v) • u + (ed u x / ed u v) • v = x := by
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp <;> unfold ed <;> ring

lemma ed_perp {u : EL F} (h : u ≠ 0) : ∃ v, ed u v = 1 := by
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun he => h (Prod.ext hx he)
    exact ⟨(-u.2⁻¹,0),by simp [ed,hy]⟩
  exact ⟨(0,u.1⁻¹),by simp [ed,hx]⟩

lemma ek_mul (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B) (u x : U) (a : F)
    (h : A x = a • A u) : B x = a • B u := by
  obtain ⟨k,rfl⟩ := hp a
  have hz : A (x - k • u) = 0 := by
    rw [map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul F, h, sub_self]
  have he := (hk _).mp hz
  rw [map_sub, map_nsmul, sub_eq_zero] at he
  rwa [Nat.cast_smul_eq_nsmul]

lemma ek_zero (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B) (u x : U) (h : ed (A u) (A x) = 0) :
    ed (B u) (B x) = 0 := by
  by_cases hu : A u = 0
  · simp [ed,(hk u).mp hu]
  obtain ⟨v,hv⟩ := ed_perp hu
  have hz := (ed_expand (show ed (A u) v ≠ 0 by rw [hv]; exact one_ne_zero) (A x)).symm
  rw [h, zero_div, zero_smul, add_zero] at hz
  rw [ek_mul hp hk u x _ hz]
  simp [ed]
  ring

lemma fit_of_ed (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B)
    (he : ∀ u x, ed (A u) (A x) = ed (B u) (B x)) : fit A B := by
  by_cases h : ∃ u v, ed (A u) (A v) ≠ 0
  · obtain ⟨u,v,hv⟩ := h
    obtain ⟨a,b,c,d,h1,hm⟩ := ed_comp hv (he u v)
    refine ⟨a,b,c,d,h1,fun x => ?_⟩
    rw [hm, he x v, he u v, he u x, ed_expand ((he u v) ▸ hv)]
  push Not at h
  by_cases h0 : ∀ x, A x = 0
  · exact ⟨1,0,0,1,by simp,fun x => by simp [eMat,(hk x).mp (h0 x),h0]; rfl⟩
  push Not at h0
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := ed_perp hu
  obtain ⟨w,hw⟩ := ed_perp (mt (hk u).mpr hu)
  have hn : ed (A u) v ≠ 0 := hv ▸ one_ne_zero
  obtain ⟨a,b,c,d,h1,hm⟩ := ed_comp hn (hv.trans hw.symm)
  refine ⟨a,b,c,d,h1,fun x => ?_⟩
  have hx := (ed_expand hn (A x)).symm
  rw [h, zero_div, zero_smul, add_zero] at hx
  rw [hm,h,zero_div,zero_smul,add_zero]
  exact ek_mul hp hk u x _ hx

noncomputable def ew {n : ℕ} (x : EW F n) := Nat.card {i // x i ≠ 0}

open Classical in
lemma ew_sum {n : ℕ} (x : EW F n) :
    ew x = ∑ i, if x i = 0 then 0 else 1 := by
  simp [ew, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

-- If two coordinates differ at one word, addition forces the opposite matching.
open Classical in
lemma cross_aux (A B C D : U →+ EL F)
    (hw : ∀ x, (if A x = 0 then 0 else 1 : ℕ) + (if B x = 0 then 0 else 1) =
      (if C x = 0 then 0 else 1) + (if D x = 0 then 0 else 1))
    {u : U} (ha : A u = 0) (hc : C u ≠ 0) : ek A D := by
  have hu := hw u
  simp only [ha,hc,ite_true,ite_false] at hu
  have hb : B u ≠ 0 := by intro h; simp [h] at hu; split_ifs at hu; omega
  have hd : D u = 0 := by by_contra h; simp [h,hb] at hu
  intro v
  have hv := hw v
  have hs := hw (u+v)
  rw [map_add,map_add,map_add,map_add,ha,hd,zero_add,zero_add] at hs
  constructor
  · intro h
    by_contra h'
    have hz : C v = 0 := by by_contra hn; simp [h,h',hn] at hv; split_ifs at hv; omega
    simp [h,h',hz,hc] at hs; split_ifs at hs; omega
  · intro h
    by_contra h'
    have hz : B v = 0 := by by_contra hn; simp [h,h',hn] at hv; split_ifs at hv; omega
    simp [h,h',hz,hb] at hs; split_ifs at hs; omega

open Classical in
lemma cross (A B C D : U →+ EL F)
    (hw : ∀ x, (if A x = 0 then 0 else 1 : ℕ) + (if B x = 0 then 0 else 1) =
      (if C x = 0 then 0 else 1) + (if D x = 0 then 0 else 1)) :
    (ek A C ∧ ek B D) ∨ (ek A D ∧ ek B C) := by
  by_cases he : ek A C
  · left
    refine ⟨he,fun x => ?_⟩
    have h := hw x
    simp only [he x, Nat.add_left_cancel_iff] at h
    split_ifs at h <;> first | omega | tauto
  right
  have hr : ek A D ∨ ek B C := by
    unfold ek at he
    push Not at he
    obtain ⟨u,hu⟩ := he
    by_cases ha : A u = 0
    · exact Or.inl (cross_aux A B C D hw ha (by tauto))
    · have h := cross_aux C D A B (fun x => (hw x).symm) (show C u = 0 by tauto) ha
      exact Or.inr fun x => (h x).symm
  rcases hr with h|h
  · refine ⟨h,fun x => ?_⟩
    have g := hw x
    simp only [h x] at g
    rw [Nat.add_comm _ (if D x = 0 then 0 else 1),Nat.add_left_cancel_iff] at g
    split_ifs at g <;> first | omega | tauto
  · refine ⟨fun x => ?_,h⟩
    have g := hw x
    simp only [h x] at g
    split_ifs at g <;> first | omega | tauto


lemma fit_pair (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    {A B : U →+ EL F} (hk : ek A B) {u v : U}
    (ha : ed (A u) (A v) ≠ 0) (he : ed (A u) (A v) = ed (B u) (B v)) : fit A B := by
  obtain ⟨a,b,c,d,h1,hm⟩ := ed_comp ha he
  refine ⟨a,b,c,d,h1,fun x => ?_⟩
  rw [hm]
  have hx := (ed_expand ha (A x)).symm
  obtain ⟨m,hm⟩ := hp (ed (A x) (A v) / ed (A u) (A v))
  obtain ⟨n,hn⟩ := hp (ed (A u) (A x) / ed (A u) (A v))
  rw [← hm,← hn,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at hx ⊢
  have hz : A (x - (m • u + n • v)) = 0 := by
    rw [map_sub,map_add,map_nsmul,map_nsmul,hx,sub_self]
  simpa [sub_eq_zero] using (hk _).mp hz

lemma ed_kern {A B : U →+ EL F}
    (hs : ∀ u v, ed (A u) (A v) + ed (B u) (B v) = 0)
    {u v : U} (ha : ed (A u) (A v) ≠ 0) (x : U) (hx : B x = 0) : A x = 0 := by
  have h1 := hs x v
  have h2 := hs u x
  have hz (y : EL F) : ed 0 y = 0 ∧ ed y 0 = 0 := by simp [ed]
  rw [hx,(hz _).1,add_zero] at h1
  rw [hx,(hz _).2,add_zero] at h2
  simpa [h1,h2] using (ed_expand ha (A x)).symm

lemma double_fit (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    (hsmall : ∀ a b : F, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b)
    {A B C D : U →+ EL F} (ha : ek A C) (hb : ek B D)
    (hs : ∀ u v, ed (A u) (A v) + ed (B u) (B v) = 0)
    (ht : ∀ u v, ed (C u) (C v) + ed (D u) (D v) = 0) :
    (fit A C ∧ fit B D) ∨ (fit B C ∧ fit A D) := by
  by_cases he : ∀ u v, ed (A u) (A v) = 0
  · have hf (u v : U) : ed (B u) (B v) = 0 := by simpa [he] using hs u v
    exact Or.inl ⟨fit_of_ed hp ha (fun u v => (he u v).trans (ek_zero hp ha u v (he u v)).symm),
      fit_of_ed hp hb (fun u v => (hf u v).trans (ek_zero hp hb u v (hf u v)).symm)⟩
  push Not at he
  obtain ⟨u,v,hu⟩ := he
  have hu' : ed (B u) (B v) ≠ 0 := by
    intro h
    exact hu (by simpa [h] using hs u v)
  have hc : ed (C u) (C v) ≠ 0 := fun h =>
    hu (ek_zero hp (A := C) (B := A) (fun x => (ha x).symm) u v h)
  have heq : ed (B u) (B v) = -ed (A u) (A v) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs u v)
  have heq' : ed (D u) (D v) = -ed (C u) (C v) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht u v)
  rcases hsmall _ _ hu hc with h|h
  · exact Or.inl ⟨fit_pair hp ha hu h, fit_pair hp hb hu' (by rw [heq,heq',h])⟩
  have hba : ek B A := fun x => ⟨ed_kern hs hu x,
    ed_kern (A := B) (B := A) (fun u v => by rw [add_comm]; exact hs u v) hu' x⟩
  exact Or.inr ⟨fit_pair hp (A := B) (B := C) (fun x => (hba x).trans (ha x)) hu'
    (by rw [heq,h,neg_neg]),fit_pair hp (A := A) (B := D)
    (fun x => (hba x).symm.trans (hb x)) hu (by rw [heq',h])⟩

open Finset
variable {n p m : ℕ}

noncomputable def eOrth (p m : ℕ) (C : AddSubgroup (EW F n)) :=
  ∀ u v : C, (∑ j ∈ range m, (∑ i, ed (u.val i) (v.val i)) ^ (p ^ j)) = 0

noncomputable def eExtend {C D : AddSubgroup (EW F n)} (f : C ≃+ D) :=
  ∃ (π : Equiv.Perm (Fin n)) (a b c d : Fin n → F),
    (∀ i, a i*d i-b i*c i = 1) ∧ ∀ u : C, ∀ i, (f u).val i =
      eMat (a i) (b i) (c i) (d i) (u.val (π.symm i))

noncomputable def eQep (F : Type) [Field F] (p m n : ℕ) : Prop :=
  ∀ C D : AddSubgroup (EW F n), eOrth p m C → eOrth p m D →
    ∀ f : C ≃+ D, (∀ u : C, ew (f u).val = ew u.val) → eExtend f

noncomputable def eAt {C : AddSubgroup (EW F n)} (i : Fin n) : C →+ EL F where
  toFun u := u.val i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eOne (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a) : eQep F p 1 1 := by
  classical
  intro C D hC hD f hw
  let A : C →+ EL F := eAt 0
  let B : C →+ EL F := (eAt 0).comp f.toAddMonoidHom
  have hk : ek A B := by
    intro u
    have h := hw u
    simp only [ew_sum, Fin.sum_univ_one] at h
    change u.val 0 = 0 ↔ (f u).val 0 = 0
    split_ifs at h <;> first | omega | tauto
  have he (u v : C) : ed (A u) (A v) = ed (B u) (B v) := by
    have h1 := hC u v
    have h2 := hD (f u) (f v)
    simp only [sum_range_one, pow_zero, pow_one, Fin.sum_univ_one] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨a,b,c,d,hd,hm⟩ := fit_of_ed hp hk he
  refine ⟨1,fun _ => a,fun _ => b,fun _ => c,fun _ => d,fun _ => hd,fun u i => ?_⟩
  fin_cases i
  exact hm u

lemma eTwo (hp : ∀ a : F, ∃ k : ℕ, (k:F) = a)
    (hsmall : ∀ a b : F, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b) : eQep F p 1 2 := by
  classical
  intro C D hC hD f hw
  let A : C →+ EL F := eAt 0
  let B : C →+ EL F := eAt 1
  let J : C →+ EL F := (eAt 0).comp f.toAddMonoidHom
  let K : C →+ EL F := (eAt 1).comp f.toAddMonoidHom
  have he (u v : C) : ed (A u) (A v)+ed (B u) (B v) = 0 := by
    have ht := hC u v
    simp only [sum_range_one,pow_zero,pow_one,Fin.sum_univ_two] at ht
    exact ht
  have he' (u v : C) : ed (J u) (J v)+ed (K u) (K v) = 0 := by
    have ht := hD (f u) (f v)
    simp only [sum_range_one,pow_zero,pow_one,Fin.sum_univ_two] at ht
    exact ht
  have h : (fit A J ∧ fit B K) ∨ (fit B J ∧ fit A K) := by
    have hmatch := cross A B J K (fun x => by
      have hx := (hw x).symm
      simp only [ew_sum,Fin.sum_univ_two] at hx
      exact hx)
    rcases hmatch with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact double_fit hp hsmall h1 h2 he he'
    · have h := double_fit hp hsmall h2 h1
        (fun u v => by rw [add_comm]; exact he u v) he'
      exact h.symm
  rcases h with ⟨⟨a,b,c,d,h1,h2⟩,⟨e,g,i,j,h3,h4⟩⟩|⟨⟨a,b,c,d,h1,h2⟩,⟨e,g,i,j,h3,h4⟩⟩
  · refine ⟨1,![a,e],![b,g],![c,i],![d,j],?_,?_⟩
    · intro t; fin_cases t
      · exact h1
      · exact h3
    · intro u t; fin_cases t
      · exact h2 u
      · exact h4 u
  · refine ⟨Equiv.swap 0 1,![a,e],![b,g],![c,i],![d,j],?_,?_⟩
    · intro t; fin_cases t
      · exact h1
      · exact h3
    · intro u t; fin_cases t
      · simpa [J,B,eAt] using h2 u
      · simpa [K,A,eAt] using h4 u

lemma ePrimeSpan [Fact (Nat.Prime p)] (x : GaloisField p 1) :
    ∃ k : ℕ, k < p ∧ (k : GaloisField p 1) = x := by
  classical
  let := Fintype.ofFinite (GaloisField p 1)
  let e := ZMod.ringEquivOfPrime (GaloisField p 1) (Fact.out : Nat.Prime p)
    (by rw [← Nat.card_eq_fintype_card,GaloisField.card p 1 (by decide),pow_one])
  obtain ⟨a,rfl⟩ := e.surjective x
  exact ⟨a.val,ZMod.val_lt a,by rw [← map_natCast e,ZMod.natCast_zmod_val]⟩

lemma eSmall [Fact (Nat.Prime p)] (hp : p ≤ 3) (a b : GaloisField p 1)
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b ∨ a = -b := by
  obtain ⟨i,hi,rfl⟩ := ePrimeSpan a
  obtain ⟨j,hj,rfl⟩ := ePrimeSpan b
  have h0 : i ≠ 0 := by intro h; simp [h] at ha
  have h1 : j ≠ 0 := by intro h; simp [h] at hb
  by_cases h : i = j
  · left; rw [h]
  right
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add,show i+j = p by omega, CharP.cast_eq_zero _ p]

noncomputable def eEnc (A : U →+ EW F n) (hA : Function.Injective A) : U ≃+ A.range :=
  AddEquiv.ofBijective A.rangeRestrict
    ⟨fun _ _ h => hA (congrArg Subtype.val h),A.rangeRestrict_surjective⟩

lemma eBad [Fact (Nat.Prime p)] (A B : U →+ EW F n) (hA : Function.Injective A) (hB : Function.Injective B)
    (hC : ∀ x y, (∑ i, ed (A x i) (A y i)) = 0)
    (hD : ∀ x y, (∑ i, ed (B x i) (B y i)) = 0)
    (hw : ∀ x, ew (B x) = ew (A x))
    (hne : ∀ (π : Equiv.Perm (Fin n)) (a b c d : Fin n → F),
      (∀ i, a i*d i-b i*c i = 1) →
      (∀ x i, B x i = eMat (a i) (b i) (c i) (d i) (A x (π.symm i))) → False) :
    ¬ eQep F p m n := by
  intro h
  let e := eEnc A hA
  let g := eEnc B hB
  let f := e.symm.trans g
  have hf (x : U) : f (e x) = g x := by simp [f]
  have ho (L : U →+ EW F n) (hL : ∀ x y, (∑ i, ed (L x i) (L y i)) = 0) :
      eOrth p m L.range := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    apply sum_eq_zero
    intro j _
    simp only [hL]
    exact zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
  obtain ⟨π,a,b,c,d,hd,he⟩ := h A.range B.range (ho A hC) (ho B hD) f (by
    intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    rw [hf]
    exact hw x)
  apply hne π a b c d hd
  intro x i
  have w := he (e x) i
  rw [hf] at w
  exact w

open Finset

noncomputable def eScaled (t : Fin n → F) : EL F →+ EW F n where
  toFun x i := (x.1,t i*x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]

lemma eScaledInj (t : Fin n → F) (i : Fin n) (ht : t i ≠ 0) :
    Function.Injective (eScaled t) := by
  intro x y he
  have h := congrFun he i
  simp [eScaled,Prod.ext_iff,ht] at h
  exact Prod.ext h.1 h.2

lemma eScaledOrth (t : Fin n → F) (ht : ∑ i, t i = 0) (x y : EL F) :
    ∑ i, ed (eScaled t x i) (eScaled t y i) = 0 := by
  have he (i : Fin n) : ed (eScaled t x i) (eScaled t y i) = t i * ed x y := by
    simp [ed,eScaled]
    ring
  simp only [he,← Finset.sum_mul,ht,zero_mul]

lemma eScaledBad [Fact (Nat.Prime p)] (s t : Fin n → F) (j : Fin n)
    (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0) (h1 : ∑ i, s i = 0) (h2 : ∑ i, t i = 0)
    (hd : ∀ i, t j ≠ s i) : ¬ eQep F p m n := by
  classical
  apply eBad _ _ (eScaledInj s j (hs j)) (eScaledInj t j (ht j))
    (eScaledOrth s h1) (eScaledOrth t h2)
  · intro x
    rw [ew_sum,ew_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [eScaled,Prod.ext_iff,ht i,hs i]
  intro π a b c d h he
  apply hd (π.symm j)
  have g := ed_map _ _ _ _ (h j)
    (eScaled s (1,0) (π.symm j)) (eScaled s (0,1) (π.symm j))
  rw [← he,← he] at g
  simpa [eScaled,ed] using g

lemma eMany [Fact (Nat.Prime p)] (hp : 3 < p) : ¬ eQep (GaloisField p 1) p 1 2 := by
  have h2 : (2 : GaloisField p 1) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (CharP.cast_eq_zero_iff (GaloisField p 1) p 2).mp h
  have h3 : (3 : GaloisField p 1) ≠ 0 := by
    have h : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using mt (CharP.cast_eq_zero_iff (GaloisField p 1) p 3).mp h
  apply eScaledBad ![1,-1] ![2,-2] 0
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp [h2]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · intro i; fin_cases i
    · change (2 : GaloisField p 1) ≠ 1
      intro h
      exact one_ne_zero (α := GaloisField p 1) (by linear_combination h)
    · change (2 : GaloisField p 1) ≠ -1
      intro h
      exact h3 (by linear_combination h)

lemma eThree [Fact (Nat.Prime 3)] : ¬ eQep (GaloisField 3 1) 3 1 3 := by
  have h3 : (3 : GaloisField 3 1) = 0 := by simpa using CharP.cast_eq_zero (GaloisField 3 1) 3
  apply eScaledBad (fun _ => 1) (fun _ => -1) 0
  · simp
  · simp
  · simp [h3]
  · simp [h3]
  · intro i h
    have : (1 : GaloisField 3 1) = 0 := by linear_combination h3 + h
    exact one_ne_zero this

noncomputable def eLine (g : F →+ F) : F →+ EW F 1 where
  toFun x _ := (g x,0)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma eLineInj {g : F →+ F} (hg : Function.Injective g) : Function.Injective (eLine g) :=
  fun _ _ h => hg (congrArg Prod.fst (congrFun h 0))

lemma eHigher [Fact (Nat.Prime p)] (hm : 1 < m) :
    ¬ eQep (GaloisField p m) p m 1 := by
  classical
  let L := GaloisField p m
  let σ := FiniteField.frobeniusAlgHom (ZMod p) L
  have hσ : σ ≠ 1 := by
    intro h
    have ho : orderOf σ = m :=
      (FiniteField.orderOf_frobeniusAlgHom (ZMod p) L).trans (GaloisField.finrank p (by omega))
    rw [h,orderOf_one] at ho
    omega
  apply eBad _ _ (eLineInj (g := AddMonoidHom.id L) Function.injective_id)
    (eLineInj (g := σ.toLinearMap.toAddMonoidHom) σ.injective)
  · simp [ed,eLine]
  · simp [ed,eLine]
  · intro x
    simp [ew_sum,eLine,Prod.ext_iff, map_eq_zero]
  intro π a b c d _ he
  have ha : ∀ x, σ x = a 0*x := by
    intro x
    simpa [eLine,eMat] using congrArg Prod.fst (he x 0)
  have h1 : a 0 = 1 := by simpa using (ha 1).symm
  apply hσ
  ext x
  rw [ha,h1,one_mul]
  rfl


-- The binary pair of Mahmoud's Example 3.4, with coordinates reordered.
noncomputable def eRep : EL F →+ EW F 3 where
  toFun x := ![x,x,0]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> simp

noncomputable def eLines : EL F →+ EW F 3 where
  toFun x := ![(x.1,0),(x.2,0),(x.1+x.2,0)]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp; ring

lemma eBinary [Fact (Nat.Prime 2)] : ¬ eQep (GaloisField 2 1) 2 1 3 := by
  classical
  have h2 : (2 : GaloisField 2 1) = 0 := by simpa using CharP.cast_eq_zero (GaloisField 2 1) 2
  have h : (1 : GaloisField 2 1)+1 = 0 := by linear_combination h2
  have cases2 (a : GaloisField 2 1) : a = 0 ∨ a = 1 := by
    obtain ⟨k,hk,rfl⟩ := ePrimeSpan a
    interval_cases k <;> simp
  apply eBad eRep eLines
  · intro x y he
    exact congrFun he 0
  · intro x y he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [eLines] at h0 h1
    exact Prod.ext h0 h1
  · intro x y
    simp [Fin.sum_univ_three,eRep,ed,← two_mul,h2]
  · intro x y
    simp [Fin.sum_univ_three,eLines,ed]
  · rintro ⟨x,y⟩
    rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
      simp [ew_sum,Fin.sum_univ_three,eRep,eLines,Prod.ext_iff,h]
  · intro π a b c d _ he
    have hz (x : EL (GaloisField 2 1)) : eLines x (π 2) = 0 := by
      rw [he,Equiv.symm_apply_apply]
      simp [eMat,eRep,Prod.ext_iff]
    have h0 := hz (1,0)
    have h1 := hz (0,1)
    generalize π 2 = i at h0 h1
    fin_cases i <;> simp [eLines,Prod.ext_iff] at h0 h1

theorem wishpool_solution : wishpool_target_prop := by
  intro p prime m hm
  let : Fact (Nat.Prime p) := ⟨prime⟩
  change IsLeast {n : ℕ | 0 < n ∧ ¬ eQep (GaloisField p m) p m n}
    (if m = 1 then (if p ≤ 3 then 3 else 2) else 1)
  by_cases hd : m = 1
  · subst m
    rw [ite_eq_left rfl]
    have hp (a : GaloisField p 1) : ∃ k : ℕ, (k:GaloisField p 1) = a := by
      obtain ⟨k,_,hk⟩ := ePrimeSpan a
      exact ⟨k,hk⟩
    by_cases hl : p ≤ 3
    · rw [ite_eq_left hl]
      refine ⟨⟨by decide,?_⟩,?_⟩
      · have : p = 2 ∨ p = 3 := by have := prime.two_le; omega
        rcases this with rfl|rfl
        · exact eBinary
        · exact eThree
      · rintro n ⟨hn,hbad⟩
        by_contra! h
        have : n = 1 ∨ n = 2 := by omega
        rcases this with rfl|rfl
        · exact hbad (eOne hp)
        · exact hbad (eTwo hp (eSmall hl))
    · rw [ite_eq_right hl]
      refine ⟨⟨by decide,eMany (by omega)⟩,?_⟩
      rintro n ⟨hn,hbad⟩
      by_contra! h
      obtain rfl : n = 1 := by omega
      exact hbad (eOne hp)
  · rw [ite_eq_right hd]
    exact ⟨⟨by decide,eHigher (by omega)⟩,fun n hn => hn.1⟩
