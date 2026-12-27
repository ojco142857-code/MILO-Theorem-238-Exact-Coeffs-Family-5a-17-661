namespace MILO.CierreFamilia_5a_17_661.Bloque2

abbrev G (R : Type) := R × R

def gm (z w : G Int) : G Int :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc (z : G Int) : G Int := (z.1, -z.2)

def gp (z : G Int) : Nat → G Int
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

def orient (z : G Int) (b : Bool) : G Int :=
  if b then gc z else z

def signsB : List Bool := [false, true]

/-- Producto cuadrado de los primos `17` y `661` en el Código #1 (`L = 5^a * 17 * 661`). -/
def N : Int := 17 ^ 2 * 661 ^ 2

/-- Lista de los 5 coeficientes exactos de soporte doble en `ℤ[i]` para `17` y `661`. -/
def exactCoeffs : List (G Int) :=
  signsB.flatMap (fun e => signsB.map fun f =>
    let z := gm (orient (gp (1, 4) 4) e) (orient (gp (6, 25) 4) f)
    (z.2, z.1)) ++ [(0, N)]

/-- **Teorema #238 de MILO (`exactCoeffs_values`):**
    Determinación exacta de los cinco vectores de soporte doble de la familia
    `L = 5^a * 17 * 661` (Código #1, Bloque Modular 2). -/
theorem exactCoeffs_values :
    exactCoeffs = [(-118558440, -43451719), (-4763640, 126180281),
      (4763640, 126180281), (118558440, -43451719), (0, 126270169)] := by decide

#print axioms exactCoeffs_values

end MILO.CierreFamilia_5a_17_661.Bloque2
