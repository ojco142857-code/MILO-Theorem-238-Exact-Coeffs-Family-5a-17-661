import Teorema238ExactCoeffsValues

namespace MILO.Teorema238Verificado

open MILO.CierreFamilia_5a_17_661.Bloque2

def norm2 (z : G Int) : Int := z.1 ^ 2 + z.2 ^ 2

def ec (i : Nat) : G Int := (exactCoeffs[i]?).getD (0, 0)

def linear (i j k : Nat) (t e f : Int) : G Int :=
  (t * (ec i).1 - e * (ec j).1 - f * (ec k).1,
   t * (ec i).2 - e * (ec j).2 - f * (ec k).2)

def value (i : Nat) (X Y : Int) : Int := (ec i).1 * X + (ec i).2 * Y

def triples : List (Nat × Nat × Nat) :=
  [(0, 1, 4), (1, 0, 4), (4, 0, 1), (0, 2, 4), (2, 0, 4), (4, 0, 2),
   (0, 3, 4), (3, 0, 4), (4, 0, 3), (1, 2, 4), (2, 1, 4), (4, 1, 2),
   (1, 3, 4), (3, 1, 4), (4, 1, 3), (2, 3, 4), (3, 2, 4), (4, 2, 3)]

def linearCoeffs : List (G Int) :=
  triples.flatMap fun (i, j, k) =>
    ([1, 2] : List Int).flatMap fun t =>
      ([1, -1] : List Int).flatMap fun e =>
        ([1, -1] : List Int).map fun f => linear i j k t e f

/-- **Motor 1:** Descomposición cuártica exacta en `ℤ[i]` para `17 = 1^2 + 4^2` y `661 = 6^2 + 25^2`:
    `gp (1, 4) 4 = (161, -240)` de norma `17^4 = 83521`, `gp (6, 25) 4 = (256921, -353400)`
    de norma `661^4 = 190899960241`, ambos primitivos, y `N = 17^2 * 661^2 = 11237^2 = 126270169`. -/
theorem descomposicion_cuarticas_gaussianas_238 :
    gp (1, 4) 4 = (161, -240) ∧
    norm2 (gp (1, 4) 4) = 17 ^ 4 ∧
    Int.gcd 161 (-240) = 1 ∧
    gp (6, 25) 4 = (256921, -353400) ∧
    norm2 (gp (6, 25) 4) = 661 ^ 4 ∧
    Int.gcd 256921 (-353400) = 1 ∧
    N = 11237 ^ 2 ∧ N = 126270169 := by
  decide

/-- **Motor 2:** Multiplicatividad universal de la norma gaussiana (`Brahmagupta-Fibonacci`),
    invariancia bajo `orient`, y conservación exacta de la norma `N^2 = 17^4 * 661^4 = 15944155579288561`
    en los 5 vectores de `exactCoeffs`. -/
theorem conservacion_norma_exacta_238 :
    (∀ z w : G Int, norm2 (gm z w) = norm2 z * norm2 w) ∧
    (∀ z : G Int, ∀ b : Bool, norm2 (orient z b) = norm2 z) ∧
    exactCoeffs.all (fun v => decide (norm2 v = N ^ 2)) = true ∧
    N ^ 2 = 15944155579288561 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro ⟨a, b⟩ ⟨c, d⟩
    simp only [norm2, gm]
    grind
  · intro ⟨a, b⟩ s
    cases s <;> simp only [orient, gc, norm2] <;> grind

/-- **Motor 3:** Simetría exacta de conjugación espejo entre pares (`ec 3` vs `ec 0` y
    `ec 2` vs `ec 1`), primitividad exacta de los 4 vectores gaussianos frente al vector
    terminal `(0, N)`, y congruencias exactas `40 ∣ x` y `y % 8 = 1` en los 5 vectores. -/
theorem simetria_conjugacion_y_paridad_238 :
    ec 3 = (-(ec 0).1, (ec 0).2) ∧
    ec 2 = (-(ec 1).1, (ec 1).2) ∧
    Int.gcd (ec 0).1 (ec 0).2 = 1 ∧
    Int.gcd (ec 1).1 (ec 1).2 = 1 ∧
    Int.gcd (ec 2).1 (ec 2).2 = 1 ∧
    Int.gcd (ec 3).1 (ec 3).2 = 1 ∧
    Int.gcd (ec 4).1 (ec 4).2 = 126270169 ∧
    exactCoeffs.all (fun v => decide (v.1 % 40 = 0 ∧ v.2 % 8 = 1)) = true := by
  decide

/-- **Motor 4:** Puente algebraico exacto hacia la reducción lineal del Bloque Modular 2:
    toda relación `t * value i = e * value j + f * value k` induce la anulación lineal
    `(linear i j k t e f).1 * X + (linear i j k t e f).2 * Y = 0`, con exactamente
    `5` coeficientes base, `18` ternas y `144` combinaciones lineales, todos distintos. -/
theorem puente_combinaciones_lineales_238 :
    (∀ i j k : Nat, ∀ t e f X Y : Int,
      t * value i X Y = e * value j X Y + f * value k X Y →
      (linear i j k t e f).1 * X + (linear i j k t e f).2 * Y = 0) ∧
    exactCoeffs.length = 5 ∧
    triples.length = 18 ∧
    linearCoeffs.length = 144 ∧
    exactCoeffs.Nodup := by
  refine ⟨?_, by decide, by decide, by simp [linearCoeffs, triples], by decide⟩
  intro i j k t e f X Y h
  simp only [linear, value] at h ⊢
  grind

/-- **Motor 5:** Necesidad constructiva de la arquitectura de `exactCoeffs`:
    - El intercambio `(z.2, z.1)` es no trivial (`ec 0 ≠ gm (gp (1, 4) 4) (gp (6, 25) 4)`).
    - Los dos pares no conjugados `ec 0` y `ec 1` son linealmente independientes sobre `ℤ`
      (`det(ec 0, ec 1) = -15166725620818800 ≠ 0`).
    - El ancla terminal `N = 126270169` satisface `17 ∣ N`, `661 ∣ N` y `N % 5 = 4 ≠ 0`
      (coprimo con `5`, habilitando la obstrucción de norma `5^(4a)` en `branch_exclusion`). -/
theorem necesidad_hipotesis_y_testigos_238 :
    ec 0 ≠ gm (gp (1, 4) 4) (gp (6, 25) 4) ∧
    (ec 0).1 * (ec 1).2 - (ec 0).2 * (ec 1).1 = -15166725620818800 ∧
    (ec 0).1 * (ec 1).2 - (ec 0).2 * (ec 1).1 ≠ 0 ∧
    N % 17 = 0 ∧ N % 661 = 0 ∧ N % 5 = 4 := by
  decide

/-- **Teorema Maestro del paquete #238:** Síntesis unificada del Teorema `#238`
    (`exactCoeffs_values`) y sus cinco motores estructurales. -/
theorem teorema_238_maestro :
    exactCoeffs = [(-118558440, -43451719), (-4763640, 126180281),
      (4763640, 126180281), (118558440, -43451719), (0, 126270169)] ∧
    (∀ z w : G Int, norm2 (gm z w) = norm2 z * norm2 w) ∧
    exactCoeffs.all (fun v => decide (norm2 v = N ^ 2)) = true ∧
    exactCoeffs.all (fun v => decide (v.1 % 40 = 0 ∧ v.2 % 8 = 1)) = true ∧
    linearCoeffs.length = 144 ∧
    N % 5 = 4 := by
  exact ⟨exactCoeffs_values,
         conservacion_norma_exacta_238.1,
         conservacion_norma_exacta_238.2.2.1,
         simetria_conjugacion_y_paridad_238.2.2.2.2.2.2.2,
         puente_combinaciones_lineales_238.2.2.2.1,
         necesidad_hipotesis_y_testigos_238.2.2.2.2.2⟩

#print axioms exactCoeffs_values
#print axioms descomposicion_cuarticas_gaussianas_238
#print axioms conservacion_norma_exacta_238
#print axioms simetria_conjugacion_y_paridad_238
#print axioms puente_combinaciones_lineales_238
#print axioms necesidad_hipotesis_y_testigos_238
#print axioms teorema_238_maestro

end MILO.Teorema238Verificado
