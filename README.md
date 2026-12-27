# Teorema #238 de MILO — Determinación Exacta de los Cinco Coeficientes Gaussianos de Soporte Doble para la Familia $L = 5^a \cdot 17 \cdot 661$ (`exactCoeffs_values`)

**Autor:** Guillermo Antonio Rojas Avilés (MILO — Honda, Tolima, Colombia)  
**Sitio web:** https://cuadradosmagicos3x3.com/  
**Identificador en el Índice Maestro de MILO:** `#238` (`MILO.CierreFamilia_5a_17_661.Bloque2.exactCoeffs_values`)  
**Fuente en el repositorio de investigación:** `FORMAL_N3/Codigo01_MILO661_Bloque2_C34_Coeficientes_Ramas.lean` (Código #1, Bloque Modular 2, líneas 94–96)  
**Verificación formal:** Lean 4.36.0 puro (`0 sorry`, `0 sorryAx`, sin `native_decide`, `0` axiomas en el teorema principal y únicamente axiomas estándar en los motores) y verificación independiente en SymPy 1.14.0 (aritmética exacta).

---

## Español

### 1. Descripción matemática del resultado

En el programa MILO para el cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad), el **Código #1** estudia la familia infinita de centros triprimos $L = 5^a \cdot 17 \cdot 661$ ($a \ge 1$) dentro del sector $N_3$ ($\omega(E) = 3$).

En el Bloque Modular 2, la reducción de las relaciones de soporte doble sobre los primos $17 = 1^2 + 4^2$ y $661 = 6^2 + 25^2$ exige calcular en aritmética entera exacta las cuatro orientaciones gaussianas de $\pi_{17}^4 \cdot \pi_{661}^4$ en $\mathbb{Z}[i]$ (con intercambio de coordenadas $(z_2, z_1)$) junto con el vector terminal $(0, N)$, donde $N = 17^2 \cdot 661^2 = 11\,237^2 = 126\,270\,169$.

> **Teorema `#238` (`MILO.CierreFamilia_5a_17_661.Bloque2.exactCoeffs_values`).**  
> Sea $\mathrm{exactCoeffs}$ la lista formada por las cuatro orientaciones $(z_2, z_1)$ de $z = \operatorname{orient}((1+4i)^4, e) \cdot \operatorname{orient}((6+25i)^4, f)$ para $(e, f) \in \{\mathrm{false}, \mathrm{true}\}^2$, seguida del par $(0, N)$ con $N = 17^2 \cdot 661^2$. Entonces:
> $$\mathrm{exactCoeffs} = \bigl[(-118\,558\,440,\; -43\,451\,719),\; (-4\,763\,640,\; 126\,180\,281),\; (4\,763\,640,\; 126\,180\,281),\; (118\,558\,440,\; -43\,451\,719),\; (0,\; 126\,270\,169)\bigr].$$

### 2. Arquitectura y cinco motores estructurales certificados

1. **Motor 1 (`descomposicion_cuarticas_gaussianas_238`, `0` axiomas):** certifica $(1+4i)^4 = (161, -240)$ (norma $17^4 = 83\,521$, $\gcd = 1$), $(6+25i)^4 = (256\,921, -353\,400)$ (norma $661^4 = 190\,899\,960\,241$, $\gcd = 1$) y $N = 11\,237^2 = 126\,270\,169$.
2. **Motor 2 (`conservacion_norma_exacta_238`):** prueba la multiplicatividad universal de la norma en $\mathbb{Z}[i]$ (Brahmagupta--Fibonacci), la invariancia bajo conjugación (`orient`) y que los **5 vectores** de `exactCoeffs` descansan exactamente sobre la circunferencia $x^2 + y^2 = N^2 = 17^4 \cdot 661^4 = 15\,944\,155\,579\,288\,561$.
3. **Motor 3 (`simetria_conjugacion_y_paridad_238`):** demuestra la simetría espejo exacta ($\mathrm{ec}(3) = (-\mathrm{ec}(0)_1, \mathrm{ec}(0)_2)$ y $\mathrm{ec}(2) = (-\mathrm{ec}(1)_1, \mathrm{ec}(1)_2)$), la primitividad exacta ($\gcd = 1$) de los cuatro vectores gaussianos frente a $\gcd(0, N) = 126\,270\,169$, y las congruencias universales $40 \mid x$ y $y \equiv 1 \pmod 8$ en los 5 vectores.
4. **Motor 4 (`puente_combinaciones_lineales_238`):** formaliza la reducción lineal $t\cdot \mathrm{value}(i) = e\cdot \mathrm{value}(j) + f\cdot \mathrm{value}(k) \implies (\mathrm{linear}\;i\;j\;k\;t\;e\;f)\cdot(X,Y)=0$, junto con los recuentos exactos ($5$ vectores distintos, $18$ ternas, $144$ combinaciones lineales).
5. **Motor 5 (`necesidad_hipotesis_y_testigos_238`):** demuestra la no trivialidad del intercambio $(z_2, z_1)$, la independencia lineal entera $\det(\mathrm{ec}(0), \mathrm{ec}(1)) = -15\,166\,725\,620\,818\,800 \neq 0$, y que $17 \mid N$, $661 \mid N$ y $N \equiv 4 \pmod 5$ (coprimo con $5$, base de la obstrucción módulo $625$ en `branch_exclusion`).
6. **Teorema Maestro (`teorema_238_maestro`):** síntesis unificada del Teorema `#238` y sus cinco motores.

### 3. Delimitación honesta del alcance

El Teorema `#238` certifica incondicionalmente los cinco vectores exactos de soporte doble del Bloque Modular 2 del Código #1 ($L = 5^a \cdot 17 \cdot 661$). Constituye la base exacta sobre la cual operan las 144 combinaciones lineales y los certificados de exclusión de ramas del Bloque 2, pero **no** cierra por sí solo el conjunto completo del Código #1 (que requiere además los bloques modulares de $c = 2$ y $c \ge 3$), el cierre global de $N_3$ ni el problema $9/9$ para $\omega(E) \ge 4$.

### 4. Contenido del paquete (12 archivos canónicos)

| Archivo | Función |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_238.pdf` / `.tex` | Artículo científico A4 (márgenes `2.5 cm`, flujo continuo, `0` desbordamientos). |
| `Demostracion_Completa_Teorema_238.pdf` / `.tex` | Demostración paso a paso autocontenida y correspondencia formal en Lean 4. |
| `Teorema238ExactCoeffsValues.lean` | Extracto puro del Teorema `#238` (`0` axiomas, sin Mathlib). |
| `Teorema238ExactCoeffsValuesVerificado.lean` | Cinco motores estructurales, `teorema_238_maestro` y `#print axioms`. |
| `VERIFICACION_FINAL_LEAN.txt` | Certificado formal de compilación en serie, axiomas y SymPy. |
| `verificacion_lean_registro.txt` | Registro íntegro de la salida del compilador Lean 4.36.0 (`-j 1`). |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake para Lean `v4.36.0` puro. |
| `README.md` | Documentación científica bilingüe (Español / English). |

---

## English

### 1. Mathematical Overview

Within the MILO research program on the $3\times 3$ magic square of nine distinct strictly positive integer squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, primitive), **Code #1** investigates the infinite three-prime family $L = 5^a \cdot 17 \cdot 661$ ($a \ge 1$) in sector $N_3$ ($\omega(E) = 3$).

**Theorem `#238`** (`MILO.CierreFamilia_5a_17_661.Bloque2.exactCoeffs_values`) determines in exact integer arithmetic the five double-support coefficient vectors built from the fourth Gaussian powers $(1+4i)^4 = 161 - 240i$ and $(6+25i)^4 = 256\,921 - 353\,400i$ together with the terminal anchor $(0, N)$ where $N = 17^2 \cdot 661^2 = 126\,270\,169$:
$$\mathrm{exactCoeffs} = \bigl[(-118\,558\,440,\; -43\,451\,719),\; (-4\,763\,640,\; 126\,180\,281),\; (4\,763\,640,\; 126\,180\,281),\; (118\,558\,440,\; -43\,451\,719),\; (0,\; 126\,270\,169)\bigr].$$

### 2. Five Verified Structural Engines

1. **Exact quartic Gaussian decompositions (`0` axioms):** $(1+4i)^4 = (161, -240)$, $(6+25i)^4 = (256\,921, -353\,400)$, both primitive, and $N = 11\,237^2 = 126\,270\,169$.
2. **Uniform norm conservation:** Brahmagupta--Fibonacci multiplicativity, conjugation invariance, and $x^2 + y^2 = N^2 = 15\,944\,155\,579\,288\,561$ across all 5 vectors.
3. **Mirror symmetry, primitivity, and congruences:** exact reflection pairing, $\gcd(|x|, |y|) = 1$ on the 4 Gaussian entries, and $40 \mid x$, $y \equiv 1 \pmod 8$ on all 5 entries.
4. **Linear reduction bridge:** exact linear vanishing from triple relations and exact counts ($5$ distinct base vectors, $18$ triples, $144$ linear combinations).
5. **Constructive necessity witnesses:** non-triviality of coordinate swap, linear independence $\det(\mathrm{ec}(0), \mathrm{ec}(1)) = -15\,166\,725\,620\,818\,800 \neq 0$, and $N \equiv 4 \pmod 5$.

### 3. Honest Scope Delimitation

Theorem `#238` unconditionally certifies the five double-support vectors of Modular Block 2 in Code #1. It does **not** by itself close all of Code #1, all of $N_3$, or the general $9/9$ problem for $\omega(E) \ge 4$.

### 4. Formal Verification (Pure Lean 4.36.0 & SymPy 1.14.0)

- **Lean 4.36.0 (pure, zero external dependencies):** serial compilation (`LEAN_NUM_THREADS=1`, `-j 1`), `EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, no `native_decide`, `0` axioms on `exactCoeffs_values` and Motor 1, standard axioms only on the remaining engines.
- **SymPy 1.14.0:** independent exact-arithmetic verification (`ALL_OK`).
