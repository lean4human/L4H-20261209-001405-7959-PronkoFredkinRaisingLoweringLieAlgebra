import Target
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace



/-! Part 1: Upper bound on `finrank (range (ad X))` in `PronkoFredkin.generated 5` -/

private abbrev W5 := PronkoFredkin.SpinWord 5
private abbrev M5 := Matrix W5 W5 ℂ


private lemma finrank_map_inj {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) (hf : Function.Injective f)
    (S : Submodule ℂ E) :
    Module.finrank ℂ (Submodule.map f S) = Module.finrank ℂ S :=
  (Submodule.equivMapOfInjective f hf S).finrank_eq.symm

private def flipWord (w : W5) : W5 := fun i => !w i

private lemma flipWord_involutive (w : W5) : flipWord (flipWord w) = w := by
  ext i; simp [flipWord]

private lemma upSpins_le (w : W5) : PronkoFredkin.upSpins w ≤ 5 := by
  unfold PronkoFredkin.upSpins
  calc (Finset.univ.filter fun site : Fin 5 => w site = true).card
      ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
    _ = 5 := by simp

private lemma upSpins_flip (w : W5) :
    PronkoFredkin.upSpins (flipWord w) + PronkoFredkin.upSpins w = 5 := by
  unfold PronkoFredkin.upSpins flipWord
  have hdisj : Disjoint
      (Finset.univ.filter fun site : Fin 5 => (!w site) = true)
      (Finset.univ.filter fun site : Fin 5 => w site = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h2] at h1
  have hunion :
      (Finset.univ.filter fun site : Fin 5 => (!w site) = true) ∪
      (Finset.univ.filter fun site : Fin 5 => w site = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simp

private def allFalse : W5 := fun _ => false
private def allTrue : W5 := fun _ => true

private lemma upSpins_eq_zero_iff (w : W5) : PronkoFredkin.upSpins w = 0 ↔ w = allFalse := by
  constructor
  · intro h
    unfold PronkoFredkin.upSpins at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    ext i
    have hi := h (Finset.mem_univ i)
    cases hw : w i
    · rfl
    · exact absurd hw hi
  · rintro rfl
    simp [PronkoFredkin.upSpins, allFalse]

private lemma upSpins_eq_five_iff (w : W5) : PronkoFredkin.upSpins w = 5 ↔ w = allTrue := by
  constructor
  · intro h
    have h0 : PronkoFredkin.upSpins (flipWord w) = 0 := by
      have := upSpins_flip w; omega
    have hf := (upSpins_eq_zero_iff (flipWord w)).mp h0
    ext i
    have hi := congr_fun hf i
    simp [flipWord, allFalse] at hi
    simp [allTrue, hi]
  · rintro rfl
    simp [PronkoFredkin.upSpins, allTrue]

private def upFin (w : W5) : Fin 6 :=
  ⟨PronkoFredkin.upSpins w, Nat.lt_succ_of_le (upSpins_le w)⟩

private def repWord (k : Fin 6) : W5 :=
  fun i => decide (i.val < k.val)

private lemma upSpins_repWord (k : Fin 6) : PronkoFredkin.upSpins (repWord k) = k.val := by
  fin_cases k <;> decide

private def J5 : M5 :=
  fun u v => if v = flipWord u then (-1 : ℂ) ^ (PronkoFredkin.upSpins u) else 0

private lemma mul_J5 (A : M5) (u v : W5) :
    (A * J5) u v = A u (flipWord v) * (-1 : ℂ) ^ (PronkoFredkin.upSpins (flipWord v)) := by
  rw [Matrix.mul_apply]
  have h : ∀ w : W5, A u w * J5 w v =
      if w = flipWord v then A u w * (-1 : ℂ) ^ (PronkoFredkin.upSpins w) else 0 := by
    intro w
    simp only [J5]
    by_cases hw : v = flipWord w
    · have hw' : w = flipWord v := by rw [hw, flipWord_involutive]
      rw [if_pos hw, if_pos hw']
    · have hw' : w ≠ flipWord v := by
        intro h'; apply hw; rw [h', flipWord_involutive]
      rw [if_neg hw, if_neg hw', mul_zero]
  simp_rw [h]
  simp

private lemma J5_mul_transpose (A : M5) (u v : W5) :
    (J5 * A.transpose) u v = (-1 : ℂ) ^ (PronkoFredkin.upSpins u) * A v (flipWord u) := by
  rw [Matrix.mul_apply]
  have h : ∀ w : W5, J5 u w * A.transpose w v =
      if w = flipWord u then (-1 : ℂ) ^ (PronkoFredkin.upSpins u) * A v w else 0 := by
    intro w
    simp only [J5, Matrix.transpose_apply]
    split_ifs <;> simp
  simp_rw [h]
  simp

private def IsBlockConst (A : M5) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : W5,
    PronkoFredkin.upSpins u₁ = PronkoFredkin.upSpins u₂ →
    PronkoFredkin.upSpins v₁ = PronkoFredkin.upSpins v₂ →
    A u₁ v₁ = A u₂ v₂

private def IsSymp5 (A : M5) : Prop :=
  J5 * A.transpose + A * J5 = 0

private def sympBlockSubalgebra : @LieSubalgebra ℂ M5 _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra :=
  letI : LieRing M5 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ M5 := LieAlgebra.ofAssociativeAlgebra
  {
  carrier := {A : M5 | IsBlockConst A ∧ IsSymp5 A}
  add_mem' := by
    rintro A B ⟨hAb, hAs⟩ ⟨hBb, hBs⟩
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ v₁ v₂ hu hv
      simp [hAb u₁ u₂ v₁ v₂ hu hv, hBb u₁ u₂ v₁ v₂ hu hv]
    · unfold IsSymp5 at hAs hBs ⊢
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      calc J5 * A.transpose + J5 * B.transpose + (A * J5 + B * J5)
          = (J5 * A.transpose + A * J5) + (J5 * B.transpose + B * J5) := by abel
        _ = 0 := by rw [hAs, hBs, add_zero]
  zero_mem' := by
    refine ⟨fun _ _ _ _ _ _ => rfl, ?_⟩
    simp [IsSymp5]
  smul_mem' := by
    rintro c A ⟨hAb, hAs⟩
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ v₁ v₂ hu hv
      simp [hAb u₁ u₂ v₁ v₂ hu hv]
    · unfold IsSymp5 at hAs ⊢
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hAs, smul_zero]
  lie_mem' := by
    rintro A B ⟨hAb, hAs⟩ ⟨hBb, hBs⟩
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ v₁ v₂ hu hv
      change (A * B - B * A) u₁ v₁ = (A * B - B * A) u₂ v₂
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      congr 1
      · apply Finset.sum_congr rfl; intro w _
        rw [hAb u₁ u₂ w w hu rfl, hBb w w v₁ v₂ rfl hv]
      · apply Finset.sum_congr rfl; intro w _
        rw [hBb u₁ u₂ w w hu rfl, hAb w w v₁ v₂ rfl hv]
    · unfold IsSymp5 at hAs hBs ⊢
      have hA : J5 * A.transpose = -(A * J5) := eq_neg_of_add_eq_zero_left hAs
      have hB : J5 * B.transpose = -(B * J5) := eq_neg_of_add_eq_zero_left hBs
      change J5 * (A * B - B * A).transpose + (A * B - B * A) * J5 = 0
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hB, hA, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        hA, hB, Matrix.mul_neg, Matrix.mul_neg, neg_neg, neg_neg,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      abel }

private lemma neg_one_pow_flip (w : W5) :
    (-1 : ℂ) ^ (PronkoFredkin.upSpins (flipWord w)) =
      -((-1 : ℂ) ^ (PronkoFredkin.upSpins w)) := by
  have h := upSpins_flip w
  have h1 : (-1 : ℂ) ^ (PronkoFredkin.upSpins (flipWord w)) *
      (-1 : ℂ) ^ (PronkoFredkin.upSpins w) = -1 := by
    rw [← pow_add, h]; norm_num
  have h2 : ((-1 : ℂ) ^ (PronkoFredkin.upSpins w)) *
      ((-1 : ℂ) ^ (PronkoFredkin.upSpins w)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ (PronkoFredkin.upSpins (flipWord w))
      = (-1 : ℂ) ^ (PronkoFredkin.upSpins (flipWord w)) *
          (((-1 : ℂ) ^ (PronkoFredkin.upSpins w)) * ((-1 : ℂ) ^ (PronkoFredkin.upSpins w))) := by
        rw [h2, mul_one]
    _ = ((-1 : ℂ) ^ (PronkoFredkin.upSpins (flipWord w)) *
          (-1 : ℂ) ^ (PronkoFredkin.upSpins w)) * (-1 : ℂ) ^ (PronkoFredkin.upSpins w) := by
        ring
    _ = -((-1 : ℂ) ^ (PronkoFredkin.upSpins w)) := by rw [h1]; ring

private lemma raising_mem_sympBlock : PronkoFredkin.raising 5 ∈ sympBlockSubalgebra := by
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ v₁ v₂ hu hv
    simp [PronkoFredkin.raising, hu, hv]
  · ext u v
    simp only [Matrix.add_apply, Matrix.zero_apply, J5_mul_transpose, mul_J5, neg_one_pow_flip]
    unfold PronkoFredkin.raising
    have hu := upSpins_flip u
    have hv := upSpins_flip v
    have hiff : PronkoFredkin.upSpins v = PronkoFredkin.upSpins (flipWord u) + 1 ↔
        PronkoFredkin.upSpins u = PronkoFredkin.upSpins (flipWord v) + 1 := by omega
    by_cases h : PronkoFredkin.upSpins v = PronkoFredkin.upSpins (flipWord u) + 1
    · have h' := hiff.mp h
      rw [if_pos h, if_pos h']
      have hsum : PronkoFredkin.upSpins u + PronkoFredkin.upSpins v = 6 := by omega
      have heq : (-1 : ℂ) ^ (PronkoFredkin.upSpins u) = (-1 : ℂ) ^ (PronkoFredkin.upSpins v) := by
        have h1 : (-1 : ℂ) ^ (PronkoFredkin.upSpins u) * (-1 : ℂ) ^ (PronkoFredkin.upSpins v) = 1 := by
          rw [← pow_add, hsum]; norm_num
        have h2 : (-1 : ℂ) ^ (PronkoFredkin.upSpins v) * (-1 : ℂ) ^ (PronkoFredkin.upSpins v) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℂ) ^ (PronkoFredkin.upSpins u)
            = ((-1 : ℂ) ^ (PronkoFredkin.upSpins u) * (-1 : ℂ) ^ (PronkoFredkin.upSpins v)) *
                (-1 : ℂ) ^ (PronkoFredkin.upSpins v) := by rw [mul_assoc, h2, mul_one]
          _ = (-1 : ℂ) ^ (PronkoFredkin.upSpins v) := by rw [h1, one_mul]
      rw [heq]; ring
    · have h' : ¬ (PronkoFredkin.upSpins u = PronkoFredkin.upSpins (flipWord v) + 1) :=
        fun hh => h (hiff.mpr hh)
      rw [if_neg h, if_neg h']; ring

private lemma lowering_mem_sympBlock : PronkoFredkin.lowering 5 ∈ sympBlockSubalgebra := by
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ v₁ v₂ hu hv
    simp [PronkoFredkin.lowering, PronkoFredkin.raising, hu, hv]
  · ext u v
    simp only [Matrix.add_apply, Matrix.zero_apply, J5_mul_transpose, mul_J5, neg_one_pow_flip]
    unfold PronkoFredkin.lowering
    simp only [Matrix.transpose_apply]
    unfold PronkoFredkin.raising
    have hu := upSpins_flip u
    have hv := upSpins_flip v
    have hiff : PronkoFredkin.upSpins (flipWord u) = PronkoFredkin.upSpins v + 1 ↔
        PronkoFredkin.upSpins (flipWord v) = PronkoFredkin.upSpins u + 1 := by omega
    by_cases h : PronkoFredkin.upSpins (flipWord u) = PronkoFredkin.upSpins v + 1
    · have h' := hiff.mp h
      rw [if_pos h, if_pos h']
      have hsum : PronkoFredkin.upSpins u + PronkoFredkin.upSpins v = 4 := by omega
      have heq : (-1 : ℂ) ^ (PronkoFredkin.upSpins u) = (-1 : ℂ) ^ (PronkoFredkin.upSpins v) := by
        have h1 : (-1 : ℂ) ^ (PronkoFredkin.upSpins u) * (-1 : ℂ) ^ (PronkoFredkin.upSpins v) = 1 := by
          rw [← pow_add, hsum]; norm_num
        have h2 : (-1 : ℂ) ^ (PronkoFredkin.upSpins v) * (-1 : ℂ) ^ (PronkoFredkin.upSpins v) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℂ) ^ (PronkoFredkin.upSpins u)
            = ((-1 : ℂ) ^ (PronkoFredkin.upSpins u) * (-1 : ℂ) ^ (PronkoFredkin.upSpins v)) *
                (-1 : ℂ) ^ (PronkoFredkin.upSpins v) := by rw [mul_assoc, h2, mul_one]
          _ = (-1 : ℂ) ^ (PronkoFredkin.upSpins v) := by rw [h1, one_mul]
      rw [heq]; ring
    · have h' : ¬ (PronkoFredkin.upSpins (flipWord v) = PronkoFredkin.upSpins u + 1) :=
        fun hh => h (hiff.mpr hh)
      rw [if_neg h, if_neg h']; ring

private lemma generated5_le_sympBlock :
    letI : LieRing M5 := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ M5 := LieAlgebra.ofAssociativeAlgebra
    PronkoFredkin.generated 5 ≤ sympBlockSubalgebra := by
  letI : LieRing M5 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ M5 := LieAlgebra.ofAssociativeAlgebra
  unfold PronkoFredkin.generated
  rw [LieSubalgebra.lieSpan_le]
  intro A hA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · exact raising_mem_sympBlock
  · exact lowering_mem_sympBlock

/-! Block-matrix multiplication to identify `X = [R, [R, [R, [R, [[R, L], R]]]]]` -/

private def blockMat (A : Matrix (Fin 6) (Fin 6) ℤ) : M5 :=
  fun u v => (A (upFin u) (upFin v) : ℂ)

private def D6 : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if i = j then (Nat.choose 5 i.val : ℤ) else 0

private lemma card_upSpins (k : Fin 6) :
    (Finset.univ.filter fun w : W5 => upFin w = k).card = Nat.choose 5 k.val := by
  fin_cases k <;> decide

private lemma mul_D6_apply (A : Matrix (Fin 6) (Fin 6) ℤ) (i k : Fin 6) :
    (A * D6) i k = A i k * (Nat.choose 5 k.val : ℤ) := by
  rw [Matrix.mul_apply]
  have h : ∀ j : Fin 6, A i j * D6 j k = if j = k then A i j * (Nat.choose 5 j.val : ℤ) else 0 := by
    intro j; simp only [D6]; split_ifs <;> simp
  simp_rw [h]
  simp

private lemma blockMat_mul (A B : Matrix (Fin 6) (Fin 6) ℤ) :
    blockMat A * blockMat B = blockMat (A * D6 * B) := by
  ext u v
  simp only [blockMat, Matrix.mul_apply]
  have hpart :
      ∑ w : W5, (A (upFin u) (upFin w) : ℂ) * (B (upFin w) (upFin v) : ℂ) =
      ∑ k : Fin 6, ∑ w ∈ Finset.univ.filter (fun w : W5 => upFin w = k),
        (A (upFin u) (upFin w) : ℂ) * (B (upFin w) (upFin v) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := upFin) (t := Finset.univ)]
    intro _ _; exact Finset.mem_univ _
  rw [hpart]
  have hinner : ∀ k : Fin 6,
      ∑ w ∈ Finset.univ.filter (fun w : W5 => upFin w = k),
        (A (upFin u) (upFin w) : ℂ) * (B (upFin w) (upFin v) : ℂ) =
      ((Nat.choose 5 k.val : ℤ) : ℂ) * ((A (upFin u) k : ℂ) * (B k (upFin v) : ℂ)) := by
    intro k
    have hconst : ∀ w ∈ Finset.univ.filter (fun w : W5 => upFin w = k),
        (A (upFin u) (upFin w) : ℂ) * (B (upFin w) (upFin v) : ℂ) =
        (A (upFin u) k : ℂ) * (B k (upFin v) : ℂ) := by
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_upSpins k, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [hinner]
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Int.cast_mul, ← Matrix.mul_apply, mul_D6_apply A (upFin u) k]
  push_cast; ring

private lemma blockMat_sub (A B : Matrix (Fin 6) (Fin 6) ℤ) :
    blockMat A - blockMat B = blockMat (A - B) := by
  ext u v; simp [blockMat]

private def comm6 (A B : Matrix (Fin 6) (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  A * D6 * B - B * D6 * A

private lemma blockMat_comm (A B : Matrix (Fin 6) (Fin 6) ℤ) :
    blockMat A * blockMat B - blockMat B * blockMat A = blockMat (comm6 A B) := by
  rw [blockMat_mul, blockMat_mul, blockMat_sub]; rfl

private def R6 : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if i.val = j.val + 1 then 1 else 0

private def L6 : Matrix (Fin 6) (Fin 6) ℤ := fun i j => R6 j i

private lemma raising_eq_blockMat : PronkoFredkin.raising 5 = blockMat R6 := by
  ext u v
  unfold PronkoFredkin.raising blockMat R6 upFin
  dsimp only
  split_ifs <;> simp

private lemma lowering_eq_blockMat : PronkoFredkin.lowering 5 = blockMat L6 := by
  ext u v
  unfold PronkoFredkin.lowering
  simp only [Matrix.transpose_apply]
  unfold PronkoFredkin.raising blockMat L6 R6 upFin
  dsimp only
  split_ifs <;> simp

private def X6 : Matrix (Fin 6) (Fin 6) ℤ :=
  let H6 := comm6 R6 L6
  let A1 := comm6 H6 R6
  let A2 := comm6 R6 A1
  let A3 := comm6 R6 A2
  let A4 := comm6 R6 A3
  comm6 R6 A4

private def H6v : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i = j then ![(-5 : ℤ), -9, -5, 5, 9, 5] i else 0

private def A1v : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i.val = j.val + 1 then ![(-40 : ℤ), -5, 100, -5, -40, 0] j else 0

private def A2v : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i.val = j.val + 2 then ![(-175 : ℤ), -1050, 1050, 175, 0, 0] j else 0

private def A3v : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i.val = j.val + 3 then ![(3500 : ℤ), -21000, 3500, 0, 0, 0] j else 0

private def A4v : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i.val = j.val + 4 then ![(140000 : ℤ), -140000, 0, 0, 0, 0] j else 0

private lemma comm6_apply (A B : Matrix (Fin 6) (Fin 6) ℤ) (i j : Fin 6) :
    comm6 A B i j =
      (∑ k : Fin 6, A i k * (Nat.choose 5 k.val : ℤ) * B k j) -
      (∑ k : Fin 6, B i k * (Nat.choose 5 k.val : ℤ) * A k j) := by
  rw [comm6, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_D6_apply]

private lemma choose5_2 : Nat.choose 5 2 = 10 := rfl
private lemma choose5_3 : Nat.choose 5 3 = 10 := rfl

private lemma H6_eq : comm6 R6 L6 = H6v := by
  ext i j; rw [comm6_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [R6, L6, H6v, choose5_2, choose5_3]

private lemma A1_eq : comm6 H6v R6 = A1v := by
  ext i j; rw [comm6_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [R6, H6v, A1v, choose5_2, choose5_3]

private lemma A2_eq : comm6 R6 A1v = A2v := by
  ext i j; rw [comm6_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [R6, A1v, A2v, choose5_2, choose5_3]

private lemma A3_eq : comm6 R6 A2v = A3v := by
  ext i j; rw [comm6_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [R6, A2v, A3v, choose5_2, choose5_3]

private lemma A4_eq : comm6 R6 A3v = A4v := by
  ext i j; rw [comm6_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [R6, A3v, A4v, choose5_2, choose5_3]

private lemma X6_eq : ∀ i j : Fin 6, X6 i j = if i = 5 ∧ j = 0 then 1400000 else 0 := by
  have hX : X6 = comm6 R6 A4v := by
    simp only [X6, H6_eq, A1_eq, A2_eq, A3_eq, A4_eq]
  intro i j
  rw [hX, comm6_apply, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [R6, A4v, choose5_2, choose5_3]

private lemma blockMat_X6_mem : blockMat X6 ∈ PronkoFredkin.generated 5 := by
  letI : LieRing M5 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ M5 := LieAlgebra.ofAssociativeAlgebra
  have hR : blockMat R6 ∈ PronkoFredkin.generated 5 := by
    rw [← raising_eq_blockMat]
    exact LieSubalgebra.subset_lieSpan (by simp)
  have hL : blockMat L6 ∈ PronkoFredkin.generated 5 := by
    rw [← lowering_eq_blockMat]
    exact LieSubalgebra.subset_lieSpan (by simp)
  have hcomm : ∀ A B, blockMat A ∈ PronkoFredkin.generated 5 →
      blockMat B ∈ PronkoFredkin.generated 5 →
      blockMat (comm6 A B) ∈ PronkoFredkin.generated 5 := by
    intro A B hA hB
    rw [← blockMat_comm]
    exact LieSubalgebra.lie_mem _ hA hB
  unfold X6
  exact hcomm _ _ hR (hcomm _ _ hR (hcomm _ _ hR (hcomm _ _ hR (hcomm _ _ (hcomm _ _ hR hL) hR))))

private lemma blockMat_X6_apply (u v : W5) :
    blockMat X6 u v = if u = allTrue ∧ v = allFalse then (1400000 : ℂ) else 0 := by
  simp only [blockMat, X6_eq]
  have hu : upFin u = 5 ↔ u = allTrue := by
    rw [Fin.ext_iff]; exact upSpins_eq_five_iff u
  have hv : upFin v = 0 ↔ v = allFalse := by
    rw [Fin.ext_iff]; exact upSpins_eq_zero_iff v
  by_cases h : upFin u = 5 ∧ upFin v = 0
  · rw [if_pos h, if_pos ⟨hu.mp h.1, hv.mp h.2⟩]; norm_num
  · have h' : ¬ (u = allTrue ∧ v = allFalse) := fun ⟨h1, h2⟩ => h ⟨hu.mpr h1, hv.mpr h2⟩
    rw [if_neg h, if_neg h']; norm_num

private def adImageMap : (Fin 6 → ℂ) →ₗ[ℂ] M5 where
  toFun f := Matrix.of fun u v =>
    (if u = allTrue then (1400000 : ℂ) * f (upFin v) else 0) -
    (if v = allFalse then (1400000 : ℂ) * (-1 : ℂ) ^ (PronkoFredkin.upSpins u) *
      f (upFin (flipWord u)) else 0)
  map_add' f g := by
    ext u v
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext u v
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma lie_X_eq_adImageMap (M : M5) (hM : M ∈ sympBlockSubalgebra) :
    blockMat X6 * M - M * blockMat X6 = adImageMap (fun k => M allFalse (repWord k)) := by
  rcases hM with ⟨hBlock, hSymp⟩
  ext u v
  simp only [Matrix.sub_apply, Matrix.mul_apply, blockMat_X6_apply, adImageMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ w : W5, (if u = allTrue ∧ w = allFalse then (1400000 : ℂ) else 0) * M w v =
      if u = allTrue then (1400000 : ℂ) * M allFalse (repWord (upFin v)) else 0 := by
    by_cases hu : u = allTrue
    · simp only [hu, true_and, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      exact hBlock allFalse allFalse v (repWord (upFin v)) rfl (by rw [upSpins_repWord]; rfl)
    · simp [hu]
  have h2 : ∑ w : W5, M u w * (if w = allTrue ∧ v = allFalse then (1400000 : ℂ) else 0) =
      if v = allFalse then (1400000 : ℂ) * (-1 : ℂ) ^ (PronkoFredkin.upSpins u) *
        M allFalse (repWord (upFin (flipWord u))) else 0 := by
    by_cases hv : v = allFalse
    · simp only [hv, and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs := congr_fun (congr_fun hSymp allFalse) u
      simp only [Matrix.add_apply, Matrix.zero_apply, J5_mul_transpose, mul_J5,
        neg_one_pow_flip] at hs
      have hflipTrue : flipWord allFalse = allTrue := by ext i; simp [flipWord, allFalse, allTrue]
      have hup0 : PronkoFredkin.upSpins allFalse = 0 := by simp [PronkoFredkin.upSpins, allFalse]
      rw [hflipTrue, hup0] at hs
      simp only [pow_zero, one_mul] at hs
      have hMu : M u allTrue = (-1 : ℂ) ^ (PronkoFredkin.upSpins u) * M allFalse (flipWord u) := by
        have h1' := eq_neg_of_add_eq_zero_left hs
        rw [h1']; ring
      rw [hMu]
      have hb : M allFalse (flipWord u) = M allFalse (repWord (upFin (flipWord u))) :=
        hBlock allFalse allFalse (flipWord u) (repWord (upFin (flipWord u))) rfl
          (by simp [upFin, upSpins_repWord])
      rw [hb]; ring
    · simp [hv]
  rw [h1, h2]; rfl

private lemma generated5_exists_ad_finrank_le_six :
    letI : LieRing M5 := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ M5 := LieAlgebra.ofAssociativeAlgebra
    ∃ x : PronkoFredkin.generated 5, x ≠ 0 ∧
      Module.finrank ℂ (LinearMap.range (LieAlgebra.ad ℂ (PronkoFredkin.generated 5) x)) ≤ 6 := by
  letI : LieRing M5 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ M5 := LieAlgebra.ofAssociativeAlgebra
  refine ⟨⟨blockMat X6, blockMat_X6_mem⟩, ?_, ?_⟩
  · intro h
    have hval : blockMat X6 = 0 := congr_arg Subtype.val h
    have h1 := congr_fun (congr_fun hval allTrue) allFalse
    rw [blockMat_X6_apply] at h1
    simp at h1
  · let inc : PronkoFredkin.generated 5 →ₗ[ℂ] M5 := (PronkoFredkin.generated 5).toSubmodule.subtype
    have hinc : Function.Injective inc := Subtype.val_injective
    have hmap : Submodule.map inc
        (LinearMap.range (LieAlgebra.ad ℂ (PronkoFredkin.generated 5) ⟨blockMat X6, blockMat_X6_mem⟩))
        ≤ LinearMap.range adImageMap := by
      rintro _ ⟨_, ⟨⟨M, hM⟩, rfl⟩, rfl⟩
      refine ⟨fun k => M allFalse (repWord k), ?_⟩
      exact (lie_X_eq_adImageMap M (generated5_le_sympBlock hM)).symm
    calc Module.finrank ℂ
            (LinearMap.range (LieAlgebra.ad ℂ (PronkoFredkin.generated 5) ⟨blockMat X6, blockMat_X6_mem⟩))
        = Module.finrank ℂ
            (Submodule.map inc
              (LinearMap.range (LieAlgebra.ad ℂ (PronkoFredkin.generated 5) ⟨blockMat X6, blockMat_X6_mem⟩))) :=
          (finrank_map_inj inc hinc _).symm
      _ ≤ Module.finrank ℂ (LinearMap.range adImageMap) := Submodule.finrank_mono hmap
      _ ≤ Module.finrank ℂ (Fin 6 → ℂ) := LinearMap.finrank_range_le adImageMap
      _ = 6 := by simp

/-! Part 2: Lower bound `7 ≤ finrank (range (ad A))` for every nonzero `A ∈ so (Fin 7) ℂ` -/

private abbrev V7 := Fin 7 → ℂ
private abbrev M7 := Matrix (Fin 7) (Fin 7) ℂ


private def wedge (u v : V7) : M7 := fun i j => u i * v j - v i * u j

private lemma wedge_transpose (u v : V7) : (wedge u v).transpose = -wedge u v := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, wedge]; ring

private lemma wedge_mem_so7 (u v : V7) : wedge u v ∈ LieAlgebra.Orthogonal.so (Fin 7) ℂ := by
  rw [LieAlgebra.Orthogonal.mem_so]; exact wedge_transpose u v

private lemma wedge_symm (u v : V7) : wedge v u = -wedge u v := by
  ext i j; simp only [Matrix.neg_apply, wedge]; ring

private lemma wedge_add_left (u₁ u₂ v : V7) : wedge (u₁ + u₂) v = wedge u₁ v + wedge u₂ v := by
  ext i j; simp [wedge]; ring

private lemma wedge_add_right (u v₁ v₂ : V7) : wedge u (v₁ + v₂) = wedge u v₁ + wedge u v₂ := by
  ext i j; simp [wedge]; ring

private lemma wedge_smul_left (c : ℂ) (u v : V7) : wedge (c • u) v = c • wedge u v := by
  ext i j; simp [wedge]; ring

private lemma wedge_smul_right (c : ℂ) (u v : V7) : wedge u (c • v) = c • wedge u v := by
  ext i j; simp [wedge]; ring

private lemma wedge_sum_left {ι : Type*} (s : Finset ι) (f : ι → V7) (v : V7) :
    wedge (∑ i ∈ s, f i) v = ∑ i ∈ s, wedge (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => ext i j; simp [wedge]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wedge_add_left, ih, Finset.sum_insert ha]

private lemma wedge_sum_right {ι : Type*} (s : Finset ι) (u : V7) (f : ι → V7) :
    wedge u (∑ i ∈ s, f i) = ∑ i ∈ s, wedge u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext i j; simp [wedge]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wedge_add_right, ih, Finset.sum_insert ha]

private lemma lie_wedge (A : M7) (hA : A.transpose = -A) (u v : V7) :
    A * wedge u v - wedge u v * A = wedge (Matrix.mulVec A u) v + wedge u (Matrix.mulVec A v) := by
  ext i j
  have hA' : ∀ k l, A k l = -A l k := by
    intro k l
    have h := congr_fun (congr_fun hA l) k
    simpa [Matrix.transpose_apply] using h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, wedge, Matrix.mulVec,
    dotProduct]
  have h1 : ∑ k : Fin 7, A i k * (u k * v j - v k * u j) =
      (∑ k : Fin 7, A i k * u k) * v j - (∑ k : Fin 7, A i k * v k) * u j := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have h2 : ∑ k : Fin 7, (u i * v k - v i * u k) * A k j =
      v i * (∑ k : Fin 7, A j k * u k) - u i * (∑ k : Fin 7, A j k * v k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [hA' k j]; ring
  rw [h1, h2]; ring

private lemma wedge_basis_linearIndependent (b : Module.Basis (Fin 7) ℂ V7) :
    LinearIndependent ℂ (fun p : {p : Fin 7 × Fin 7 // p.1 < p.2} => wedge (b p.1.1) (b p.1.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  rcases q with ⟨⟨i, j⟩, hij⟩
  let f : V7 →ₗ[ℂ] ℂ := b.coord i
  let g : V7 →ₗ[ℂ] ℂ := b.coord j
  have eval_lin : ∀ (L : V7 →ₗ[ℂ] ℂ) (u : V7),
      ∑ a : Fin 7, u a * L (Pi.single a 1) = L u := by
    intro L u
    have hu : u = ∑ a : Fin 7, u a • Pi.single a (1 : ℂ) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [map_smul, smul_eq_mul]
  have eval_wedge : ∀ u v : V7,
      ∑ a : Fin 7, ∑ d : Fin 7, f (Pi.single a 1) * wedge u v a d * g (Pi.single d 1) =
      f u * g v - f v * g u := by
    intro u v
    have hsum : ∀ a : Fin 7,
        ∑ d : Fin 7, f (Pi.single a 1) * (u a * v d - v a * u d) * g (Pi.single d 1) =
        (u a * f (Pi.single a 1)) * (∑ d : Fin 7, v d * g (Pi.single d 1)) -
        (v a * f (Pi.single a 1)) * (∑ d : Fin 7, u d * g (Pi.single d 1)) := by
      intro a
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    simp_rw [wedge, hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, eval_lin]
  have hzero : ∑ a : Fin 7, ∑ d : Fin 7,
      f (Pi.single a 1) * (∑ p : {p : Fin 7 × Fin 7 // p.1 < p.2},
        c p • wedge (b p.1.1) (b p.1.2)) a d * g (Pi.single d 1) = 0 := by
    rw [hc]; simp
  have hswap : ∑ a : Fin 7, ∑ d : Fin 7,
      f (Pi.single a 1) * (∑ p : {p : Fin 7 × Fin 7 // p.1 < p.2},
        c p • wedge (b p.1.1) (b p.1.2)) a d * g (Pi.single d 1) =
      ∑ p : {p : Fin 7 × Fin 7 // p.1 < p.2},
        c p * (f (b p.1.1) * g (b p.1.2) - f (b p.1.2) * g (b p.1.1)) := by
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨⟨k, l⟩, hkl⟩ _
    have := eval_wedge (b k) (b l)
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _; ring
  rw [hswap] at hzero
  have hterm : ∀ p : {p : Fin 7 × Fin 7 // p.1 < p.2},
      c p * (f (b p.1.1) * g (b p.1.2) - f (b p.1.2) * g (b p.1.1)) =
      if p = ⟨(i, j), hij⟩ then c ⟨(i, j), hij⟩ else 0 := by
    rintro ⟨⟨k, l⟩, hkl⟩
    simp only [f, g, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hp : (⟨(k, l), hkl⟩ : {p : Fin 7 × Fin 7 // p.1 < p.2}) = ⟨(i, j), hij⟩
    · have hkl_eq : k = i ∧ l = j := by
        simpa [Subtype.ext_iff, Prod.ext_iff] using hp
      rcases hkl_eq with ⟨rfl, rfl⟩
      have hne : k ≠ l := ne_of_lt hkl
      simp [hne, hne.symm]
    · rw [if_neg hp]
      have hnot1 : ¬ (k = i ∧ l = j) := by
        rintro ⟨rfl, rfl⟩; exact hp rfl
      have hnot2 : ¬ (l = i ∧ k = j) := by
        rintro ⟨rfl, rfl⟩; exact absurd (lt_trans hkl hij) (lt_irrefl _)
      by_cases hki : k = i
      · have hlj : l ≠ j := fun h => hnot1 ⟨hki, h⟩
        have hli : l ≠ i := fun h => by
          have : k < l := hkl
          omega
        simp [hki, hlj, hli]
      · by_cases hli : l = i
        · have hkj : k ≠ j := fun h => hnot2 ⟨hli, h⟩
          simp [hki, hli, hkj]
        · simp [hki, hli]
  simp_rw [hterm] at hzero
  simpa using hzero

/-! Evenness of the rank of a skew-symmetric matrix over `ℂ` -/

private lemma even_finrank_of_nondeg_alt (A : M7) (hA : A.transpose = -A)
    (U : Submodule ℂ V7)
    (hnd : ∀ u ∈ U, (∀ v ∈ U, dotProduct u (Matrix.mulVec A v) = 0) → u = 0) :
    Even (Module.finrank ℂ U) := by
  have hskew : ∀ u v : V7, dotProduct u (Matrix.mulVec A v) = -(dotProduct v (Matrix.mulVec A u)) := by
    intro u v
    have h1 : dotProduct u (Matrix.mulVec A v) = dotProduct (Matrix.mulVec A.transpose u) v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have halt : ∀ u : V7, dotProduct u (Matrix.mulVec A u) = 0 := by
    intro u
    have h := hskew u u
    have h2 : (2 : ℂ) * (dotProduct u (Matrix.mulVec A u)) = 0 := by
      have : dotProduct u (Matrix.mulVec A u) + dotProduct u (Matrix.mulVec A u) = 0 := by calc dotProduct u (Matrix.mulVec A u) + dotProduct u (Matrix.mulVec A u) = -(dotProduct u (Matrix.mulVec A u)) + dotProduct u (Matrix.mulVec A u) := congrArg (· + _) h
        _ = 0 := neg_add_cancel _
      rw [two_mul]; exact this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  suffices ∀ n : ℕ, ∀ U : Submodule ℂ V7, Module.finrank ℂ U = n →
      (∀ u ∈ U, (∀ v ∈ U, dotProduct u (Matrix.mulVec A v) = 0) → u = 0) → Even n from
    this (Module.finrank ℂ U) U rfl hnd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hdim hndU
    by_cases hn0 : n = 0
    · rw [hn0]; exact Even.zero
    · have hU_ne : U ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        exact hn0 hdim.symm
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      have hexv : ∃ v ∈ U, dotProduct u (Matrix.mulVec A v) ≠ 0 := by
        by_contra h
        push_neg at h
        exact hu0 (hndU u huU h)
      obtain ⟨v₀, hv₀U, hB0⟩ := hexv
      let v : V7 := (dotProduct u (Matrix.mulVec A v₀))⁻¹ • v₀
      have hvU : v ∈ U := U.smul_mem _ hv₀U
      have hBuv : dotProduct u (Matrix.mulVec A v) = 1 := by
        simp only [v, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        exact inv_mul_cancel₀ hB0
      have hBvu : dotProduct v (Matrix.mulVec A u) = -1 := by rw [hskew, hBuv]
      let P : Submodule ℂ V7 := Submodule.span ℂ ({u, v} : Set V7)
      let U' : Submodule ℂ V7 :=
        { carrier := {w ∈ U | dotProduct u (Matrix.mulVec A w) = 0 ∧ dotProduct v (Matrix.mulVec A w) = 0}
          add_mem' := by
            rintro x y ⟨hxU, hxu, hxv⟩ ⟨hyU, hyu, hyv⟩
            refine ⟨U.add_mem hxU hyU, ?_, ?_⟩
            · rw [Matrix.mulVec_add, dotProduct_add, hxu, hyu, add_zero]
            · rw [Matrix.mulVec_add, dotProduct_add, hxv, hyv, add_zero]
          zero_mem' := ⟨U.zero_mem, by simp, by simp⟩
          smul_mem' := by
            rintro c x ⟨hxU, hxu, hxv⟩
            refine ⟨U.smul_mem c hxU, ?_, ?_⟩
            · rw [Matrix.mulVec_smul, dotProduct_smul, hxu, smul_zero]
            · rw [Matrix.mulVec_smul, dotProduct_smul, hxv, smul_zero] }
      have hP_le : P ≤ U := by
        rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl <;> assumption
      have hU'_le : U' ≤ U := fun _ hx => hx.1
      have hdisj : Disjoint P U' := by
        rw [Submodule.disjoint_def]
        intro x hxP hxU'
        rw [Submodule.mem_span_pair] at hxP
        rcases hxP with ⟨a, b, rfl⟩
        rcases hxU' with ⟨_, hxu, hxv⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, dotProduct_smul, halt u, hBuv] at hxu
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, dotProduct_smul, hBvu, halt v] at hxv
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, mul_neg, add_zero, neg_eq_zero] at hxu hxv
        rw [hxu, hxv]; simp
      have hsup : P ⊔ U' = U := by
        apply le_antisymm (sup_le hP_le hU'_le)
        intro w hwU
        let a : ℂ := -(dotProduct v (Matrix.mulVec A w))
        let b : ℂ := dotProduct u (Matrix.mulVec A w)
        let w' : V7 := w - (a • u + b • v)
        have hp : a • u + b • v ∈ P := by
          rw [Submodule.mem_span_pair]; exact ⟨a, b, rfl⟩
        have hw' : w' ∈ U' := by
          refine ⟨U.sub_mem hwU (hP_le hp), ?_, ?_⟩
          · simp only [w', a, b, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
              dotProduct_sub, dotProduct_add, dotProduct_smul, halt u, hBuv, smul_eq_mul]
            ring
          · simp only [w', a, b, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
              dotProduct_sub, dotProduct_add, dotProduct_smul, halt v, hBvu, smul_eq_mul]
            ring
        have heq : w = (a • u + b • v) + w' := by simp [w']
        rw [heq]
        exact Submodule.add_mem_sup hp hw'
      have hdimP : Module.finrank ℂ P = 2 := by
        have hli : LinearIndependent ℂ ![u, v] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h1 : dotProduct u (Matrix.mulVec A (c 0 • u + c 1 • v)) = 0 := by
            have hc' : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
            rw [hc', Matrix.mulVec_zero, dotProduct_zero]
          have h2 : dotProduct v (Matrix.mulVec A (c 0 • u + c 1 • v)) = 0 := by
            have hc' : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
            rw [hc', Matrix.mulVec_zero, dotProduct_zero]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            dotProduct_add, dotProduct_smul, dotProduct_smul, halt u, hBuv] at h1
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            dotProduct_add, dotProduct_smul, dotProduct_smul, hBvu, halt v] at h2
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one, mul_neg, add_zero, neg_eq_zero] at h1 h2
          intro k; fin_cases k <;> assumption
        have hrange : Submodule.span ℂ (Set.range ![u, v]) = P := by
          dsimp only [P]; congr 1; ext x
          simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
        rw [← hrange, finrank_span_eq_card hli]; simp
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq P U'
      rw [hsup, hdim, hdimP, hdisj.eq_bot, finrank_bot, add_zero] at hadd
      have hndU' : ∀ x ∈ U', (∀ y ∈ U', dotProduct x (Matrix.mulVec A y) = 0) → x = 0 := by
        intro x hxU' hx0
        apply hndU x hxU'.1
        intro w hwU
        rw [← hsup, Submodule.mem_sup] at hwU
        rcases hwU with ⟨p, hp, q, hq, rfl⟩
        rw [Matrix.mulVec_add, dotProduct_add, hx0 q hq, add_zero]
        rw [Submodule.mem_span_pair] at hp
        rcases hp with ⟨a, b, rfl⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, dotProduct_smul,
          hskew x u, hxU'.2.1, hskew x v, hxU'.2.2]
        simp
      have hlt : Module.finrank ℂ U' < n := by omega
      have heven' := ih (Module.finrank ℂ U') hlt U' rfl hndU'
      have hn_eq : n = Module.finrank ℂ U' + 2 := by omega
      rw [hn_eq]
      exact heven'.add (by decide)

private lemma even_rank_skewSymmetric (A : M7) (hA : A.transpose = -A) :
    Even (Module.finrank ℂ (LinearMap.range (Matrix.toLin' A))) := by
  let T : V7 →ₗ[ℂ] V7 := Matrix.toLin' A
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hdim : Module.finrank ℂ U = Module.finrank ℂ (LinearMap.range T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T) U
    rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2
    omega
  rw [← hdim]
  apply even_finrank_of_nondeg_alt A hA U
  intro u huU hu0
  have hAu : Matrix.mulVec A u = 0 := by
    have hall : ∀ v : V7, dotProduct u (Matrix.mulVec A v) = 0 := by
      intro v
      have hv : v ∈ LinearMap.ker T ⊔ U := by rw [hU.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hv
      rcases hv with ⟨k, hk, w, hw, rfl⟩
      rw [Matrix.mulVec_add, dotProduct_add, hu0 w hw, add_zero]
      have hk0 : Matrix.mulVec A k = 0 := hk
      rw [hk0, dotProduct_zero]
    ext i
    have hi := hall (Pi.single i 1)
    have h1 : dotProduct u (Matrix.mulVec A (Pi.single i 1)) = dotProduct (Matrix.mulVec A.transpose u) (Pi.single i 1) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_single, mul_one, neg_eq_zero] at hi
    exact hi
  have huKer : u ∈ LinearMap.ker T := hAu
  have huBot : u ∈ LinearMap.ker T ⊓ U := ⟨huKer, huU⟩
  rw [hU.inf_eq_bot] at huBot
  exact huBot

private lemma rank_ge_two_of_ne_zero (A : M7) (hA : A.transpose = -A) (hne : A ≠ 0) :
    2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) := by
  have hev := even_rank_skewSymmetric A hA
  have hpos : 0 < Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) := by
    by_contra h0
    have hdim0 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) = 0 := by omega
    have hbot : LinearMap.range (Matrix.toLin' A) = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    apply hne
    ext i j
    have hmem : Matrix.toLin' A (Pi.single j 1) ∈ LinearMap.range (Matrix.toLin' A) :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have hi := congr_fun hmem i
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using hi
  rcases hev with ⟨k, hk⟩
  omega

/-! Helper: adapted basis of `V7` for `W = range T` and `K = ker T` -/

private lemma exists_adapted_basis (W K : Submodule ℂ V7)
    (hWK : Module.finrank ℂ W + Module.finrank ℂ K = 7) :
    let d := Module.finrank ℂ (W ⊓ K : Submodule ℂ V7)
    let r := Module.finrank ℂ W
    ∃ b : Module.Basis (Fin 7) ℂ V7,
      (∀ i : Fin 7, i.val < d → b i ∈ W ∧ b i ∈ K) ∧
      (∀ i : Fin 7, i.val < r → b i ∈ W) ∧
      (∀ i : Fin 7, r ≤ i.val → i.val < 7 - d → b i ∈ K) := by
  intro d r
  let I : Submodule ℂ V7 := W ⊓ K
  have hI_le_W : I ≤ W := inf_le_left
  have hI_le_K : I ≤ K := inf_le_right
  let bI := Module.finBasis ℂ I
  let I_in_W : Submodule ℂ W := I.comap W.subtype
  obtain ⟨W'_sub, hW'_sub⟩ := Submodule.exists_isCompl I_in_W
  let W' : Submodule ℂ V7 := W'_sub.map W.subtype
  let I_in_K : Submodule ℂ K := I.comap K.subtype
  obtain ⟨K'_sub, hK'_sub⟩ := Submodule.exists_isCompl I_in_K
  let K' : Submodule ℂ V7 := K'_sub.map K.subtype
  obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl (W ⊔ K)
  let bW' := Module.finBasis ℂ W'
  let bK' := Module.finBasis ℂ K'
  let bZ := Module.finBasis ℂ Z
  have hdim_I : Module.finrank ℂ I = d := rfl
  have hdim_W' : Module.finrank ℂ W' = r - d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq I_in_W W'_sub
    rw [hW'_sub.sup_eq_top, hW'_sub.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have hIinW : Module.finrank ℂ I_in_W = d := by
      have hmap : I_in_W.map W.subtype = I :=
        Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      rw [← hdim_I, ← hmap]
      exact (finrank_map_inj W.subtype Subtype.val_injective I_in_W).symm
    have hW'eq : Module.finrank ℂ W' = Module.finrank ℂ W'_sub :=
      finrank_map_inj W.subtype Subtype.val_injective W'_sub
    omega
  have hdim_K' : Module.finrank ℂ K' = (7 - r) - d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq I_in_K K'_sub
    rw [hK'_sub.sup_eq_top, hK'_sub.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have hIinK : Module.finrank ℂ I_in_K = d := by
      have hmap : I_in_K.map K.subtype = I :=
        Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      rw [← hdim_I, ← hmap]
      exact (finrank_map_inj K.subtype Subtype.val_injective I_in_K).symm
    have hK'eq : Module.finrank ℂ K' = Module.finrank ℂ K'_sub :=
      finrank_map_inj K.subtype Subtype.val_injective K'_sub
    omega
  have hdim_WK : Module.finrank ℂ (W ⊔ K : Submodule ℂ V7) = 7 - d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
    have hd_le : d ≤ r := Submodule.finrank_mono hI_le_W
    omega
  have hdim_Z : Module.finrank ℂ Z = d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ K) Z
    rw [hZ.sup_eq_top, hZ.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim_WK] at h1
    have hd_le : d ≤ 7 := by
      have := Submodule.finrank_mono hI_le_W; omega
    have hv7 : Module.finrank ℂ V7 = 7 := by simp [V7]
    omega
  have hd_le_r : d ≤ r := Submodule.finrank_mono hI_le_W
  have hd_le_K : d ≤ 7 - r := by
    have := Submodule.finrank_mono hI_le_K; omega
  let f : Fin 7 → V7 := fun i =>
    if h1 : i.val < d then (bI ⟨i.val, by omega⟩ : V7)
    else if h2 : i.val < r then (bW' ⟨i.val - d, by omega⟩ : V7)
    else if h3 : i.val < 7 - d then (bK' ⟨i.val - r, by omega⟩ : V7)
    else (bZ ⟨i.val - (7 - d), by omega⟩ : V7)
  have hW'_le : W' ≤ W := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hK'_le : K' ≤ K := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hW_eq : I ⊔ W' = W := by
    have hmap : (I_in_W ⊔ W'_sub).map W.subtype = W := by
      rw [hW'_sub.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])] at hmap
    exact hmap
  have hK_eq : I ⊔ K' = K := by
    have hmap : (I_in_K ⊔ K'_sub).map K.subtype = K := by
      rw [hK'_sub.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])] at hmap
    exact hmap
  have hspan : Submodule.span ℂ (Set.range f) = ⊤ := by
    have hI_le : I ≤ Submodule.span ℂ (Set.range f) := by
      intro x hx
      have hx' : (⟨x, hx⟩ : I) ∈ Submodule.span ℂ (Set.range bI) := by
        rw [bI.span_eq]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span I.subtype hx'
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj : j.val < d := by omega
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp only [f, hj, ↓reduceDIte]
      rfl
    have hW'_le_s : W' ≤ Submodule.span ℂ (Set.range f) := by
      intro x hx
      have hx' : (⟨x, hx⟩ : W') ∈ Submodule.span ℂ (Set.range bW') := by
        rw [bW'.span_eq]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span W'.subtype hx'
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj : j.val < r - d := by omega
      refine ⟨⟨d + j.val, by omega⟩, ?_⟩
      simp only [f, show ¬ (d + j.val < d) by omega, ↓reduceDIte, show d + j.val < r by omega]
      congr 1; apply Subtype.ext; simp
    have hK'_le_s : K' ≤ Submodule.span ℂ (Set.range f) := by
      intro x hx
      have hx' : (⟨x, hx⟩ : K') ∈ Submodule.span ℂ (Set.range bK') := by
        rw [bK'.span_eq]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span K'.subtype hx'
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj : j.val < (7 - r) - d := by omega
      refine ⟨⟨r + j.val, by omega⟩, ?_⟩
      simp only [f, show ¬ (r + j.val < d) by omega, ↓reduceDIte,
        show ¬ (r + j.val < r) by omega, show r + j.val < 7 - d by omega]
      congr 1; apply Subtype.ext; simp
    have hZ_le_s : Z ≤ Submodule.span ℂ (Set.range f) := by
      intro x hx
      have hx' : (⟨x, hx⟩ : Z) ∈ Submodule.span ℂ (Set.range bZ) := by
        rw [bZ.span_eq]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span Z.subtype hx'
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj : j.val < d := by omega
      refine ⟨⟨7 - d + j.val, by omega⟩, ?_⟩
      simp only [f, show ¬ (7 - d + j.val < d) by omega, ↓reduceDIte,
        show ¬ (7 - d + j.val < r) by omega, show ¬ (7 - d + j.val < 7 - d) by omega]
      congr 1; apply Subtype.ext; simp
    rw [eq_top_iff, ← hZ.sup_eq_top, ← hW_eq, ← hK_eq]
    exact sup_le (sup_le (sup_le hI_le hW'_le_s) (sup_le hI_le hK'_le_s)) hZ_le_s
  let hb : Module.Basis (Fin 7) ℂ V7 :=
    basisOfTopLeSpanOfCardEqFinrank f (by rw [hspan]) (by simp [V7])
  have hbf : ∀ i : Fin 7, hb i = f i := fun i => by
    simp [hb, coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro i hi
    rw [hbf i]; simp only [f, hi, ↓reduceDIte]
    exact (bI ⟨i.val, by omega⟩).2
  · intro i hi
    rw [hbf i]; simp only [f]
    by_cases h1 : i.val < d
    · simp only [h1, ↓reduceDIte]; exact (bI ⟨i.val, by omega⟩).2.1
    · simp only [h1, ↓reduceDIte, hi]; exact hW'_le (bW' ⟨i.val - d, by omega⟩).2
  · intro i hi1 hi2
    rw [hbf i]; simp only [f, show ¬ i.val < d by omega, ↓reduceDIte,
      show ¬ i.val < r by omega, hi2]
    exact hK'_le (bK' ⟨i.val - r, by omega⟩).2

/-! Main lower bound on `so (Fin 7) ℂ` -/

private lemma so7_ad_finrank_ge_seven (A : LieAlgebra.Orthogonal.so (Fin 7) ℂ) (hAne : A ≠ 0) :
    7 ≤ Module.finrank ℂ (LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.Orthogonal.so (Fin 7) ℂ) A)) := by
  let Am : M7 := A.1
  have hA : Am.transpose = -Am := (LieAlgebra.Orthogonal.mem_so (Fin 7) ℂ Am).mp A.2
  have hAm_ne : Am ≠ 0 := fun h => hAne (Subtype.ext h)
  let T : V7 →ₗ[ℂ] V7 := Matrix.toLin' Am
  let W : Submodule ℂ V7 := LinearMap.range T
  let K : Submodule ℂ V7 := LinearMap.ker T
  have hWK : Module.finrank ℂ W + Module.finrank ℂ K = 7 := by
    have := LinearMap.finrank_range_add_finrank_ker T
    simpa [V7] using this
  have hr_even := even_rank_skewSymmetric Am hA
  have hr_ge2 := rank_ge_two_of_ne_zero Am hA hAm_ne
  have hr_le6 : Module.finrank ℂ W ≤ 6 := by
    have hle7 : Module.finrank ℂ W ≤ 7 := by
      simpa [V7, Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le W
    rcases hr_even with ⟨k, hk⟩
    change Module.finrank ℂ W = k + k at hk
    omega
  set r := Module.finrank ℂ W
  set d := Module.finrank ℂ (W ⊓ K : Submodule ℂ V7)
  have hd_le_r : d ≤ r := Submodule.finrank_mono inf_le_left
  have hd_le_K : d ≤ 7 - r := by
    have := Submodule.finrank_mono (inf_le_right : (W ⊓ K : Submodule ℂ V7) ≤ K)
    omega
  obtain ⟨b, hbI, hbW, hbK⟩ := exists_adapted_basis W K hWK
  letI : LieRing M7 := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ M7 := LieAlgebra.ofAssociativeAlgebra
  let inc : LieAlgebra.Orthogonal.so (Fin 7) ℂ →ₗ[ℂ] M7 :=
    (LieAlgebra.Orthogonal.so (Fin 7) ℂ).toSubmodule.subtype
  let R : Submodule ℂ M7 :=
    Submodule.map inc (LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.Orthogonal.so (Fin 7) ℂ) A))
  have hR_dim : Module.finrank ℂ R =
      Module.finrank ℂ (LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.Orthogonal.so (Fin 7) ℂ) A)) :=
    finrank_map_inj inc Subtype.val_injective _
  rw [← hR_dim]
  have hmem_R : ∀ u v : V7, wedge (Matrix.mulVec Am u) v + wedge u (Matrix.mulVec Am v) ∈ R := by
    intro u v
    rw [← lie_wedge Am hA u v]
    refine ⟨LieAlgebra.ad ℂ _ A ⟨wedge u v, wedge_mem_so7 u v⟩, LinearMap.mem_range_self _ _, ?_⟩
    rfl
  have hWK_mem_R : ∀ w k : V7, w ∈ W → k ∈ K → wedge w k ∈ R := by
    intro w k ⟨u, hu⟩ hk
    have h1 := hmem_R u k
    have hk0 : Matrix.mulVec Am k = 0 := hk
    have hu' : Matrix.mulVec Am u = w := hu
    rw [hu', hk0] at h1
    have hw0 : wedge u 0 = 0 := by ext i j; simp [wedge]
    rw [hw0, add_zero] at h1
    exact h1
  have hKW_mem_R : ∀ k w : V7, k ∈ K → w ∈ W → wedge k w ∈ R := by
    intro k w hk hw
    rw [wedge_symm]
    exact R.neg_mem (hWK_mem_R w k hw hk)
  let P21 := {p : Fin 7 × Fin 7 // p.1 < p.2}
  let wfam : P21 → M7 := fun p => wedge (b p.1.1) (b p.1.2)
  have hli21 : LinearIndependent ℂ wfam := wedge_basis_linearIndependent b
  let inSWK (p : P21) : Prop :=
    (p.1.1.val < r ∧ r ≤ p.1.2.val ∧ p.1.2.val < 7 - d) ∨
    (p.1.1.val < d ∧ p.1.2.val < r)
  have hSWK_mem : ∀ p : P21, inSWK p → wfam p ∈ R := by
    rintro ⟨⟨i, j⟩, hij⟩ (⟨hi, hj1, hj2⟩ | ⟨hi, hj⟩)
    · exact hWK_mem_R (b i) (b j) (hbW i hi) (hbK j hj1 hj2)
    · exact hKW_mem_R (b i) (b j) (hbI i hi).2 (hbW j hj)
  have hcard_le : ∀ s : Finset P21, (∀ p ∈ s, wfam p ∈ R) → s.card ≤ Module.finrank ℂ R := by
    intro s hs
    have hsub : Submodule.span ℂ (wfam '' (s : Set P21)) ≤ R := by
      rw [Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩; exact hs p hp
    have hli_s : LinearIndependent ℂ (fun p : s => wfam p.1) :=
      hli21.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun p : s => wfam p.1) = wfam '' (s : Set P21) := by
      ext x; simp
    calc s.card = Fintype.card s := (Fintype.card_coe s).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun p : s => wfam p.1))) :=
          (finrank_span_eq_card hli_s).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (wfam '' (s : Set P21))) := by rw [hrange]
      _ ≤ Module.finrank ℂ R := Submodule.finrank_mono hsub
  have hr_cases : r = 2 ∨ r = 4 ∨ r = 6 := by
    rcases hr_even with ⟨k, hk⟩; omega
  have hplus1 : ∀ (s : Finset P21) (z : M7),
      (∀ p ∈ s, wfam p ∈ R) → z ∈ R →
      z ∉ Submodule.span ℂ (wfam '' (s : Set P21)) →
      s.card + 1 ≤ Module.finrank ℂ R := by
    intro s z hs hz hz_not
    let S := Submodule.span ℂ (wfam '' (s : Set P21))
    have hS_le : S ≤ R := by
      rw [Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩; exact hs p hp
    have hS_dim : Module.finrank ℂ S = s.card := by
      have hli_s : LinearIndependent ℂ (fun p : s => wfam p.1) :=
        hli21.comp Subtype.val Subtype.val_injective
      have hrange : Set.range (fun p : s => wfam p.1) = wfam '' (s : Set P21) := by ext x; simp
      have hS_eq : S = Submodule.span ℂ (Set.range (fun p : s => wfam p.1)) := by dsimp only [S]; rw [hrange]
      rw [hS_eq, finrank_span_eq_card hli_s, Fintype.card_coe]
    have hlt : S < R := lt_of_le_of_ne hS_le (fun h => by rw [← h] at hz; exact hz_not hz)
    have hdim_lt : Module.finrank ℂ S < Module.finrank ℂ R := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hwedge_expand : ∀ u v : V7,
      wedge u v = ∑ p : P21, (b.repr u p.1.1 * b.repr v p.1.2 - b.repr v p.1.1 * b.repr u p.1.2) • wfam p := by
    intro u v
    have hu : u = ∑ i : Fin 7, b.repr u i • b i := (b.sum_repr u).symm
    have hv : v = ∑ j : Fin 7, b.repr v j • b j := (b.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    rw [wedge_sum_left]
    simp_rw [wedge_sum_right, wedge_smul_left, wedge_smul_right, smul_smul]
    ext a c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wfam, wedge]
    have hpair : ∀ i j : Fin 7,
        (b.repr u i * b.repr v j) * (b i a * b j c - b j a * b i c) =
        b.repr u i * b.repr v j * b i a * b j c - b.repr u i * b.repr v j * b j a * b i c := by
      intro i j; ring
    simp_rw [hpair]
    have hsub : ∀ p : P21,
        (b.repr u p.1.1 * b.repr v p.1.2 - b.repr v p.1.1 * b.repr u p.1.2) *
          (b p.1.1 a * b p.1.2 c - b p.1.2 a * b p.1.1 c) =
        (b.repr u p.1.1 * b.repr v p.1.2 * b p.1.1 a * b p.1.2 c -
         b.repr u p.1.1 * b.repr v p.1.2 * b p.1.2 a * b p.1.1 c) +
        (b.repr u p.1.2 * b.repr v p.1.1 * b p.1.2 a * b p.1.1 c -
         b.repr u p.1.2 * b.repr v p.1.1 * b p.1.1 a * b p.1.2 c) := by
      intro p; ring
    simp_rw [hsub]
    let g : Fin 7 → Fin 7 → ℂ := fun i j =>
      b.repr u i * b.repr v j * b i a * b j c - b.repr u i * b.repr v j * b j a * b i c
    change ∑ i : Fin 7, ∑ j : Fin 7, g i j = ∑ p : P21, (g p.1.1 p.1.2 + g p.1.2 p.1.1)
    rw [← Fintype.sum_prod_type']
    have hdiag : ∀ i : Fin 7, g i i = 0 := by intro i; simp [g]
    have hsplit : ∑ q : Fin 7 × Fin 7, g q.1 q.2 =
        (∑ q ∈ Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.1 < q.2), g q.1 q.2) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.2 < q.1), g q.1 q.2) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.1 < q.2))
          (Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.2 < q.1)) := by
        rw [Finset.disjoint_filter]; intro q _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      rw [← Finset.sum_union hdisj]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hq
      have heq : q.1 = q.2 := le_antisymm (not_lt.mp hq.2) (not_lt.mp hq.1)
      rw [heq]; exact hdiag q.2
    rw [hsplit]
    have hswap_sum :
        ∑ q ∈ Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.2 < q.1), g q.1 q.2 =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.1 < q.2), g q.2 q.1 := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro q₁ _ q₂ _ h
        exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro q _; rfl
    rw [hswap_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_subtype (Finset.univ.filter (fun q : Fin 7 × Fin 7 => q.1 < q.2))
      (fun q => by simp) (fun q => g q.1 q.2 + g q.2 q.1)
  have hnot_mem_span : ∀ (s : Finset P21) (c : P21 → ℂ) (q : P21),
      q ∉ s → c q ≠ 0 →
      (∑ p : P21, c p • wfam p) ∉ Submodule.span ℂ (wfam '' (s : Set P21)) := by
    intro s c q hq hcq hmem
    have hrange : wfam '' (s : Set P21) = Set.range (fun p : s => wfam p.1) := by ext x; simp
    rw [hrange, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨f, hf⟩
    let c' : P21 → ℂ := fun p => if hp : p ∈ s then f ⟨p, hp⟩ else 0
    have hf' : ∑ p : P21, c' p • wfam p = ∑ p : P21, c p • wfam p := by
      rw [← hf]
      have hfsum : f.sum (fun i a => a • wfam i.1) = ∑ i : s, f i • wfam i.1 :=
        Finsupp.sum_fintype f (fun i a => a • wfam i.1) (fun _ => zero_smul _ _)
      rw [hfsum]
      have h1 : ∑ p : P21, c' p • wfam p = ∑ p ∈ s, c' p • wfam p := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp; simp [c', hp]
      rw [h1]
      refine (Finset.sum_coe_sort s (fun p => c' p • wfam p)).symm.trans ?_
      apply Finset.sum_congr rfl; rintro ⟨p, hp⟩ _; simp [c', hp]
    have hdiff : ∑ p : P21, (c p - c' p) • wfam p = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hf', sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp hli21) (fun p => c p - c' p) hdiff q
    simp only [c', hq, ↓reduceDIte, sub_zero] at h0
    exact hcq h0
  classical
  let sWK : Finset P21 := Finset.univ.filter inSWK
  have hsWK_mem : ∀ p ∈ sWK, wfam p ∈ R := fun p hp => hSWK_mem p (Finset.mem_filter.mp hp).2
  rcases hr_cases with hr2 | hr4 | hr6
  · have h7 : 7 ≤ sWK.card := by
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd_cases with hd | hd | hd <;>
        (simp only [sWK, inSWK, hr2, hd]; decide)
    exact le_trans h7 (hcard_le sWK hsWK_mem)
  · by_cases hd3 : d = 3
    · have h6 : sWK.card = 6 := by
        simp only [sWK, inSWK, hr4, hd3]; decide
      have hb3_notK : b 3 ∉ K := by
        intro h3K
        have hsub : Submodule.span ℂ (Set.range (fun i : Fin 4 => b ⟨i.val, by omega⟩)) ≤ W ⊓ K := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          have hi : i.val < 3 ∨ i.val = 3 := by omega
          rcases hi with h | h
          · exact hbI ⟨i.val, by omega⟩ (by dsimp; omega)
          · have heq : (⟨i.val, by omega⟩ : Fin 7) = 3 := by ext; exact h
            dsimp only; rw [heq]; exact ⟨hbW 3 (show (3 : Fin 7).val < r by rw [hr4]; decide), h3K⟩
        have hli4 : LinearIndependent ℂ (fun i : Fin 4 => b ⟨i.val, by omega⟩) :=
          b.linearIndependent.comp (fun i : Fin 4 => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (Fin.mk.inj h))
        have hdim4 : 4 ≤ d := by
          calc 4 = Fintype.card (Fin 4) := by simp
            _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin 4 => b ⟨i.val, by omega⟩))) :=
                (finrank_span_eq_card hli4).symm
            _ ≤ d := Submodule.finrank_mono hsub
        omega
      have hAb3_ne : Matrix.mulVec Am (b 3) ≠ 0 := hb3_notK
      have hAb3_W : Matrix.mulVec Am (b 3) ∈ W := LinearMap.mem_range_self T (b 3)
      have hAb6_W : Matrix.mulVec Am (b 6) ∈ W := LinearMap.mem_range_self T (b 6)
      have hW_repr : ∀ w ∈ W, ∀ k : Fin 7, 4 ≤ k.val → b.repr w k = 0 := by
        intro w hw k hk
        have hWspan : Submodule.span ℂ (Set.range (fun i : Fin 4 => b ⟨i.val, by omega⟩)) = W := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hbW _ (by have := i.isLt; dsimp; omega)
          · have hli4 : LinearIndependent ℂ (fun i : Fin 4 => b ⟨i.val, by omega⟩) :=
              b.linearIndependent.comp (fun i : Fin 4 => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (Fin.mk.inj h))
            rw [finrank_span_eq_card hli4, Fintype.card_fin]; exact hr4.symm
        rw [← hWspan, Finsupp.mem_span_range_iff_exists_finsupp] at hw
        rcases hw with ⟨g, rfl⟩
        have hgsum : g.sum (fun i a => a • b ⟨i.val, by omega⟩) = ∑ i : Fin 4, g i • b ⟨i.val, by omega⟩ :=
          Finsupp.sum_fintype g (fun i a => a • b ⟨i.val, by omega⟩) (fun _ => zero_smul _ _)
        rw [hgsum, map_sum]
        simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        apply Finset.sum_eq_zero; intro i _
        have hne : (⟨i.val, by omega⟩ : Fin 7) ≠ k := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
        simp [hne]
      have hexm : ∃ m : Fin 7, m.val < 4 ∧ b.repr (Matrix.mulVec Am (b 3)) m ≠ 0 := by
        by_contra h
        push_neg at h
        apply hAb3_ne
        rw [← b.sum_repr (Matrix.mulVec Am (b 3))]
        apply Finset.sum_eq_zero; intro m _
        by_cases hm : m.val < 4
        · rw [h m hm, zero_smul]
        · rw [hW_repr _ hAb3_W m (by omega), zero_smul]
      obtain ⟨m, hm4, hcm⟩ := hexm
      let z : M7 := wedge (Matrix.mulVec Am (b 6)) (b 3) + wedge (b 6) (Matrix.mulVec Am (b 3))
      have hzR : z ∈ R := hmem_R (b 6) (b 3)
      have hz_exp : z = ∑ p : P21,
          ((b.repr (Matrix.mulVec Am (b 6)) p.1.1 * b.repr (b 3) p.1.2 - b.repr (b 3) p.1.1 * b.repr (Matrix.mulVec Am (b 6)) p.1.2) +
           (b.repr (b 6) p.1.1 * b.repr (Matrix.mulVec Am (b 3)) p.1.2 - b.repr (Matrix.mulVec Am (b 3)) p.1.1 * b.repr (b 6) p.1.2)) • wfam p := by
        simp only [z, hwedge_expand, ← Finset.sum_add_distrib, ← add_smul]
      let q : P21 := ⟨(m, 6), by change m.val < 6; omega⟩
      have hq_not : q ∉ sWK := by
        simp only [sWK, Finset.mem_filter, Finset.mem_univ, true_and, inSWK, hr4, hd3, q]
        omega
      have hcq_ne :
          ((b.repr (Matrix.mulVec Am (b 6)) m * b.repr (b 3) 6 - b.repr (b 3) m * b.repr (Matrix.mulVec Am (b 6)) 6) +
           (b.repr (b 6) m * b.repr (Matrix.mulVec Am (b 3)) 6 - b.repr (Matrix.mulVec Am (b 3)) m * b.repr (b 6) 6)) ≠ 0 := by
        have h1 : b.repr (b 3) 6 = 0 := by simp [Module.Basis.repr_self]
        have h2 : b.repr (Matrix.mulVec Am (b 6)) 6 = 0 := hW_repr _ hAb6_W 6 (by decide)
        have h3 : b.repr (b 6) m = 0 := by
          have hne : (6 : Fin 7) ≠ m := by intro h; have := congr_arg Fin.val h; omega
          simp [Module.Basis.repr_self, hne]
        have h4 : b.repr (b 6) 6 = 1 := by simp [Module.Basis.repr_self]
        rw [h1, h2, h3, h4]
        simp [hcm]
      have hz_not : z ∉ Submodule.span ℂ (wfam '' (sWK : Set P21)) := by
        rw [hz_exp]
        exact hnot_mem_span sWK _ q hq_not hcq_ne
      have h7 := hplus1 sWK z hsWK_mem hzR hz_not
      omega
    · have h7 : 7 ≤ sWK.card := by
        have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
        rcases hd_cases with hd | hd | hd <;>
          (simp only [sWK, inSWK, hr4, hd]; decide)
      exact le_trans h7 (hcard_le sWK hsWK_mem)
  · by_cases hd0 : d = 0
    · have h6 : sWK.card = 6 := by
        simp only [sWK, inSWK, hr6, hd0]; decide
      have hW_repr : ∀ w ∈ W, b.repr w 6 = 0 := by
        intro w hw
        have hWspan : Submodule.span ℂ (Set.range (fun i : Fin 6 => b ⟨i.val, by omega⟩)) = W := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hbW _ (show i.val < r by rw [hr6]; exact i.isLt)
          · have hli6 : LinearIndependent ℂ (fun i : Fin 6 => b ⟨i.val, by omega⟩) :=
              b.linearIndependent.comp (fun i : Fin 6 => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (Fin.mk.inj h))
            rw [finrank_span_eq_card hli6, Fintype.card_fin]; exact hr6.symm
        rw [← hWspan, Finsupp.mem_span_range_iff_exists_finsupp] at hw
        rcases hw with ⟨g, rfl⟩
        have hgsum : g.sum (fun i a => a • b ⟨i.val, by omega⟩) = ∑ i : Fin 6, g i • b ⟨i.val, by omega⟩ :=
          Finsupp.sum_fintype g (fun i a => a • b ⟨i.val, by omega⟩) (fun _ => zero_smul _ _)
        rw [hgsum, map_sum]
        simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        apply Finset.sum_eq_zero; intro i _
        have hne : (⟨i.val, by omega⟩ : Fin 7) ≠ 6 := by intro h; have h' := congr_arg Fin.val h; dsimp at h'; have := i.isLt; omega
        simp [hne]
      have hex_nz : ∃ i j : Fin 7, i.val < 6 ∧ j.val < 6 ∧
          wedge (Matrix.mulVec Am (b i)) (b j) + wedge (b i) (Matrix.mulVec Am (b j)) ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hoff : ∀ i k : Fin 7, i.val < 6 → k.val < 6 → k ≠ i → b.repr (Matrix.mulVec Am (b i)) k = 0 := by
          intro i k hi hk hki
          have hexj : ∃ j : Fin 7, j.val < 6 ∧ j ≠ i ∧ j ≠ k := by
            by_cases h0 : (0 : Fin 7) ≠ i ∧ (0 : Fin 7) ≠ k
            · exact ⟨0, by decide, h0.1, h0.2⟩
            · by_cases h1 : (1 : Fin 7) ≠ i ∧ (1 : Fin 7) ≠ k
              · exact ⟨1, by decide, h1.1, h1.2⟩
              · exact ⟨2, by decide,
                  by intro h; subst h; omega,
                  by intro h; subst h; omega⟩
          obtain ⟨j, hj, hji, hjk⟩ := hexj
          have hz := hall i j hi hj
          rw [hwedge_expand, hwedge_expand, ← Finset.sum_add_distrib] at hz
          simp_rw [← add_smul] at hz
          have h0 := Fintype.linearIndependent_iff.mp hli21 _ hz
          by_cases hkj : k < j
          · have hq := h0 ⟨(k, j), hkj⟩
            simp only [Module.Basis.repr_self, Finsupp.single_apply,
              show j ≠ k from hjk, show i ≠ k from hki.symm, show i ≠ j from hji.symm,
              ↓reduceIte, mul_one, mul_zero, zero_mul, sub_zero, add_zero] at hq
            simpa using hq
          · have hjk' : j < k := lt_of_le_of_ne (not_lt.mp hkj) hjk
            have hq := h0 ⟨(j, k), hjk'⟩
            simp only [Module.Basis.repr_self, Finsupp.single_apply,
              show j ≠ k from hjk, show i ≠ k from hki.symm, show i ≠ j from hji.symm,
              show k ≠ j from hjk.symm, ↓reduceIte, mul_one, mul_zero, zero_mul,
              zero_sub, add_zero, neg_eq_zero] at hq
            simpa using hq
        have hdiag_sum : ∀ i j : Fin 7, i < j → j.val < 6 →
            b.repr (Matrix.mulVec Am (b i)) i + b.repr (Matrix.mulVec Am (b j)) j = 0 := by
          intro i j hij hj
          have hz := hall i j (by omega) hj
          rw [hwedge_expand, hwedge_expand, ← Finset.sum_add_distrib] at hz
          simp_rw [← add_smul] at hz
          have hq := Fintype.linearIndependent_iff.mp hli21 _ hz ⟨(i, j), hij⟩
          have hne : i ≠ j := ne_of_lt hij
          simp only [Module.Basis.repr_self, Finsupp.single_apply, hne, hne.symm,
            ↓reduceIte, mul_one, mul_zero, zero_mul, sub_zero] at hq
          simpa using hq
        have h01 := hdiag_sum 0 1 (by decide) (by decide)
        have h02 := hdiag_sum 0 2 (by decide) (by decide)
        have h12 := hdiag_sum 1 2 (by decide) (by decide)
        have h00 : b.repr (Matrix.mulVec Am (b 0)) 0 = 0 := by
          have h2 : (2 : ℂ) * b.repr (Matrix.mulVec Am (b 0)) 0 = 0 := by
            have := congr_arg₂ (· - ·) (congr_arg₂ (· + ·) h01 h02) h12
            simp only [add_zero, sub_zero] at this
            rw [← this]; ring
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        have hAb0 : Matrix.mulVec Am (b 0) = 0 := by
          rw [← b.sum_repr (Matrix.mulVec Am (b 0))]
          apply Finset.sum_eq_zero; intro k _
          by_cases hk0 : k = 0
          · rw [hk0, h00, zero_smul]
          · by_cases hk6 : k.val < 6
            · rw [hoff 0 k (by decide) hk6 hk0, zero_smul]
            · have hk_eq : k = 6 := by ext; omega
              rw [hk_eq, hW_repr (Matrix.mulVec Am (b 0)) (LinearMap.mem_range_self T (b 0)), zero_smul]
        have hmem_I : b 0 ∈ (W ⊓ K : Submodule ℂ V7) := ⟨hbW 0 (show (0 : Fin 7).val < r by rw [hr6]; decide), hAb0⟩
        have hbot : (W ⊓ K : Submodule ℂ V7) = ⊥ := Submodule.finrank_eq_zero.mp hd0
        rw [hbot, Submodule.mem_bot] at hmem_I
        exact b.ne_zero 0 hmem_I
      obtain ⟨i, j, hi, hj, hz_ne⟩ := hex_nz
      let z : M7 := wedge (Matrix.mulVec Am (b i)) (b j) + wedge (b i) (Matrix.mulVec Am (b j))
      have hzR : z ∈ R := hmem_R (b i) (b j)
      have hz_exp : z = ∑ p : P21,
          ((b.repr (Matrix.mulVec Am (b i)) p.1.1 * b.repr (b j) p.1.2 - b.repr (b j) p.1.1 * b.repr (Matrix.mulVec Am (b i)) p.1.2) +
           (b.repr (b i) p.1.1 * b.repr (Matrix.mulVec Am (b j)) p.1.2 - b.repr (Matrix.mulVec Am (b j)) p.1.1 * b.repr (b i) p.1.2)) • wfam p := by
        simp only [z, hwedge_expand, ← Finset.sum_add_distrib, ← add_smul]
      have hexq : ∃ q : P21, q ∉ sWK ∧
          ((b.repr (Matrix.mulVec Am (b i)) q.1.1 * b.repr (b j) q.1.2 - b.repr (b j) q.1.1 * b.repr (Matrix.mulVec Am (b i)) q.1.2) +
           (b.repr (b i) q.1.1 * b.repr (Matrix.mulVec Am (b j)) q.1.2 - b.repr (Matrix.mulVec Am (b j)) q.1.1 * b.repr (b i) q.1.2)) ≠ 0 := by
        by_contra h
        push_neg at h
        apply hz_ne
        change z = 0
        rw [hz_exp]
        apply Finset.sum_eq_zero; intro q _
        by_cases hq : q ∈ sWK
        · have hq6 : q.1.2 = 6 := by
            have := (Finset.mem_filter.mp hq).2
            simp only [inSWK, hr6, hd0] at this
            ext; omega
          rw [hq6, hW_repr (Matrix.mulVec Am (b i)) (LinearMap.mem_range_self T (b i)),
            hW_repr (Matrix.mulVec Am (b j)) (LinearMap.mem_range_self T (b j)),
            hW_repr _ (hbW i (show i.val < r by rw [hr6]; exact hi)), hW_repr _ (hbW j (show j.val < r by rw [hr6]; exact hj))]
          simp
        · rw [h q hq, zero_smul]
      obtain ⟨q, hq_not, hcq_ne⟩ := hexq
      have hz_not : z ∉ Submodule.span ℂ (wfam '' (sWK : Set P21)) := by
        rw [hz_exp]; exact hnot_mem_span sWK _ q hq_not hcq_ne
      have h7 := hplus1 sWK z hsWK_mem hzR hz_not
      omega
    · have hd1 : d = 1 := by omega
      have h5 : sWK.card = 5 := by
        simp only [sWK, inSWK, hr6, hd1]; decide
      have hW_repr : ∀ w ∈ W, b.repr w 6 = 0 := by
        intro w hw
        have hWspan : Submodule.span ℂ (Set.range (fun i : Fin 6 => b ⟨i.val, by omega⟩)) = W := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hbW _ (show i.val < r by rw [hr6]; exact i.isLt)
          · have hli6 : LinearIndependent ℂ (fun i : Fin 6 => b ⟨i.val, by omega⟩) :=
              b.linearIndependent.comp (fun i : Fin 6 => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (Fin.mk.inj h))
            rw [finrank_span_eq_card hli6, Fintype.card_fin]; exact hr6.symm
        rw [← hWspan, Finsupp.mem_span_range_iff_exists_finsupp] at hw
        rcases hw with ⟨g, rfl⟩
        have hgsum : g.sum (fun i a => a • b ⟨i.val, by omega⟩) = ∑ i : Fin 6, g i • b ⟨i.val, by omega⟩ :=
          Finsupp.sum_fintype g (fun i a => a • b ⟨i.val, by omega⟩) (fun _ => zero_smul _ _)
        rw [hgsum, map_sum]
        simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        apply Finset.sum_eq_zero; intro i _
        have hne : (⟨i.val, by omega⟩ : Fin 7) ≠ 6 := by intro h; have h' := congr_arg Fin.val h; dsimp at h'; have := i.isLt; omega
        simp [hne]
      have hli12 : LinearIndependent ℂ ![Matrix.mulVec Am (b 1), Matrix.mulVec Am (b 2)] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hker : c 0 • b 1 + c 1 • b 2 ∈ K := by
          change Matrix.mulVec Am (c 0 • b 1 + c 1 • b 2) = 0
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          simpa [Fin.sum_univ_two] using hc
        have hKspan : Submodule.span ℂ ({b 0} : Set V7) = K := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le, Set.singleton_subset_iff]; exact (hbI 0 (by omega)).2
          · rw [finrank_span_singleton (b.ne_zero 0)]; omega
        rw [← hKspan, Submodule.mem_span_singleton] at hker
        rcases hker with ⟨a, ha⟩
        have hcomb : a • b 0 - c 0 • b 1 - c 1 • b 2 = 0 := by
          rw [ha]; abel
        have hrepr := congr_arg b.repr hcomb
        have h1 := congr_arg (fun f => f 1) hrepr
        have h2 := congr_arg (fun f => f 2) hrepr
        simp only [map_sub, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_sub,
          Finsupp.coe_smul, Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          Finsupp.single_apply, smul_eq_mul] at h1 h2
        have hc0 : c 0 = 0 := by simpa using h1
        have hc1 : c 1 = 0 := by simpa using h2
        intro k; fin_cases k <;> assumption
      let z₁ : M7 := wedge (Matrix.mulVec Am (b 6)) (b 1) + wedge (b 6) (Matrix.mulVec Am (b 1))
      let z₂ : M7 := wedge (Matrix.mulVec Am (b 6)) (b 2) + wedge (b 6) (Matrix.mulVec Am (b 2))
      have hz₁R : z₁ ∈ R := hmem_R (b 6) (b 1)
      have hz₂R : z₂ ∈ R := hmem_R (b 6) (b 2)
      let fam7 : (sWK ⊕ Fin 2) → M7 := Sum.elim (fun p => wfam p.1) ![z₁, z₂]
      have hfam7_mem : ∀ x, fam7 x ∈ R := by
        rintro (⟨p, hp⟩ | k)
        · exact hsWK_mem p hp
        · fin_cases k <;> assumption
      have hli7 : LinearIndependent ℂ fam7 := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcoeff_m6 : ∀ m : Fin 7, m.val < 6 →
            c (Sum.inr 0) * (-(b.repr (Matrix.mulVec Am (b 1)) m)) +
            c (Sum.inr 1) * (-(b.repr (Matrix.mulVec Am (b 2)) m)) = 0 := by
          intro m hm
          let cSWK : P21 → ℂ := fun p => if hp : p ∈ sWK then c (Sum.inl ⟨p, hp⟩) else 0
          let cz : Fin 2 → P21 → ℂ := fun k p =>
            let j : Fin 7 := if k = 0 then 1 else 2
            (b.repr (Matrix.mulVec Am (b 6)) p.1.1 * b.repr (b j) p.1.2 - b.repr (b j) p.1.1 * b.repr (Matrix.mulVec Am (b 6)) p.1.2) +
            (b.repr (b 6) p.1.1 * b.repr (Matrix.mulVec Am (b j)) p.1.2 - b.repr (Matrix.mulVec Am (b j)) p.1.1 * b.repr (b 6) p.1.2)
          have htot : ∑ p : P21, (cSWK p + c (Sum.inr 0) * cz 0 p + c (Sum.inr 1) * cz 1 p) • wfam p = 0 := by
            have h1 : ∑ x : sWK ⊕ Fin 2, c x • fam7 x =
                (∑ p : sWK, c (Sum.inl p) • wfam p.1) + (c (Sum.inr 0) • z₁ + c (Sum.inr 1) • z₂) := by
              rw [Fintype.sum_sum_type, Fin.sum_univ_two]; rfl
            rw [h1] at hc
            have hSWK_eq : ∑ p : sWK, c (Sum.inl p) • wfam p.1 = ∑ p : P21, cSWK p • wfam p := by
              have h1' : ∑ p : P21, cSWK p • wfam p = ∑ p ∈ sWK, cSWK p • wfam p := by
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro p _ hp; simp [cSWK, hp]
              rw [h1', ← Finset.sum_coe_sort sWK (fun p => cSWK p • wfam p)]
              apply Finset.sum_congr rfl; rintro ⟨p, hp⟩ _; simp [cSWK, hp]
            have hz1_eq : z₁ = ∑ p : P21, cz 0 p • wfam p := by
              simp only [z₁, cz, ↓reduceIte, hwedge_expand, ← Finset.sum_add_distrib, ← add_smul]
            have hz2_eq : z₂ = ∑ p : P21, cz 1 p • wfam p := by
              simp only [z₂, cz, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, hwedge_expand,
                ← Finset.sum_add_distrib, ← add_smul]
            simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← hz1_eq, ← hz2_eq]
            rw [← hSWK_eq, add_assoc]; exact hc
          have hq := Fintype.linearIndependent_iff.mp hli21 _ htot ⟨(m, 6), by change m.val < 6; omega⟩
          have hq_not : (⟨(m, 6), by change m.val < 6; omega⟩ : P21) ∉ sWK := by
            simp only [sWK, Finset.mem_filter, Finset.mem_univ, true_and, inSWK, hr6, hd1]; omega
          have hcz : ∀ k : Fin 2, cz k ⟨(m, 6), by change m.val < 6; omega⟩ =
              -(b.repr (Matrix.mulVec Am (b (if k = 0 then 1 else 2))) m) := by
            intro k
            simp only [cz]
            have h1 : b.repr (b (if k = 0 then 1 else 2)) 6 = 0 := by
              fin_cases k <;> simp [Module.Basis.repr_self]
            have h2 : b.repr (Matrix.mulVec Am (b 6)) 6 = 0 := hW_repr (Matrix.mulVec Am (b 6)) (LinearMap.mem_range_self T (b 6))
            have h3 : b.repr (b 6) m = 0 := by
              have hne : (6 : Fin 7) ≠ m := by intro h; have := congr_arg Fin.val h; omega
              simp [Module.Basis.repr_self, hne]
            have h4 : b.repr (b 6) 6 = 1 := by simp [Module.Basis.repr_self]
            rw [h1, h2, h3, h4]; ring
          simp only [cSWK, hq_not, ↓reduceDIte, zero_add, hcz 0, hcz 1, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.one_ne_ofNat] at hq
          exact hq
        have hlin : c (Sum.inr 0) • (Matrix.mulVec Am (b 1)) + c (Sum.inr 1) • (Matrix.mulVec Am (b 2)) = 0 := by
          apply b.repr.injective
          ext m
          simp only [map_add, map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_smul,
            Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          by_cases hm : m.val < 6
          · have h := hcoeff_m6 m hm
            have : -(c (Sum.inr 0) * b.repr (Matrix.mulVec Am (b 1)) m + c (Sum.inr 1) * b.repr (Matrix.mulVec Am (b 2)) m) = 0 := by
              rw [← h]; ring
            exact neg_eq_zero.mp this
          · have hm6 : m = 6 := by ext; omega
            rw [hm6, hW_repr (Matrix.mulVec Am (b 1)) (LinearMap.mem_range_self T (b 1)),
              hW_repr (Matrix.mulVec Am (b 2)) (LinearMap.mem_range_self T (b 2))]; ring
        have hc_inr : ∀ k : Fin 2, c (Sum.inr k) = 0 :=
          Fintype.linearIndependent_iff.mp hli12 (fun k => c (Sum.inr k))
            (by simpa [Fin.sum_univ_two] using hlin)
        have hc_inl : ∀ p : sWK, c (Sum.inl p) = 0 := by
          rw [Fintype.sum_sum_type, Fin.sum_univ_two, hc_inr 0, hc_inr 1] at hc
          simp only [zero_smul, add_zero] at hc
          have hli_s : LinearIndependent ℂ (fun p : sWK => wfam p.1) :=
            hli21.comp Subtype.val Subtype.val_injective
          exact Fintype.linearIndependent_iff.mp hli_s (fun p => c (Sum.inl p)) hc
        rintro (p | k)
        · exact hc_inl p
        · exact hc_inr k
      have hsub : Submodule.span ℂ (Set.range fam7) ≤ R := by
        rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact hfam7_mem x
      calc 7 = sWK.card + 2 := by omega
        _ = Fintype.card (sWK ⊕ Fin 2) := by simp
        _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fam7)) := (finrank_span_eq_card hli7).symm
        _ ≤ Module.finrank ℂ R := Submodule.finrank_mono hsub


/-- Disproof of `wishpool_target_prop` at `N = 5`: `PronkoFredkin.generated 5` contains a nonzero
element `x` with `finrank (range (ad x)) ≤ 6`, whereas every nonzero element `A ∈ so (Fin 7) ℂ`
satisfies `7 ≤ finrank (range (ad A))`. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  have h5 := htarget 5 (by decide)
  simp only [show (5 + 1) / 2 = 3 by decide, show 5 % 2 = 1 by decide, ↓reduceIte,
    show 2 * 3 + 1 = 7 by decide] at h5
  rcases h5 with ⟨e⟩
  obtain ⟨x, hx0, hle6⟩ := generated5_exists_ad_finrank_le_six
  have hex0 : e x ≠ 0 := by
    intro h; exact hx0 (e.injective (by rw [map_zero]; exact h))
  have hge7 := so7_ad_finrank_ge_seven (e x) hex0
  letI : LieRing (Matrix (PronkoFredkin.SpinWord 5) (PronkoFredkin.SpinWord 5) ℂ) :=
    LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Matrix (PronkoFredkin.SpinWord 5) (PronkoFredkin.SpinWord 5) ℂ) :=
    LieAlgebra.ofAssociativeAlgebra
  have hmap : Submodule.map (e : PronkoFredkin.generated 5 →ₗ[ℂ] LieAlgebra.Orthogonal.so (Fin 7) ℂ)
      (LinearMap.range (LieAlgebra.ad ℂ (PronkoFredkin.generated 5) x)) =
      LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.Orthogonal.so (Fin 7) ℂ) (e x)) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LieAlgebra.ad_apply]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨e z, (e.map_lie x z).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨⁅x, e.symm w⁆, ⟨e.symm w, rfl⟩, ?_⟩
      simp [e.map_lie]
  have heq : Module.finrank ℂ (LinearMap.range (LieAlgebra.ad ℂ (PronkoFredkin.generated 5) x)) =
      Module.finrank ℂ (LinearMap.range (LieAlgebra.ad ℂ (LieAlgebra.Orthogonal.so (Fin 7) ℂ) (e x))) := by
    rw [← hmap]
    exact (finrank_map_inj
      (e : PronkoFredkin.generated 5 →ₗ[ℂ] LieAlgebra.Orthogonal.so (Fin 7) ℂ) e.injective _).symm
  omega
