import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast
namespace CollectiveLeaf
open ReplayFast

def rootDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def prevDec (w : Nat) : Nat := (List.range 33).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5e017705d816c05ac1660590161057c15e057015a055c10d043010b04281090420104040c10203f80d303480d103400cf03380c903200c3025009302480900228088021c08601c006e01b006a019c05f0154054014c04b0128049012002f00b802b0094024006c01a00640180058014 else (if page < 2 then 0xa502930a1c27009bc26e09a826909a026609902630988261097825c096c25a0960253093824208f423b08e823908e023508c823007e41f807dc1f607d41f407cc1f207c41f007b01ea079c1e4078c1e1077c1d907581d307401c907201c707001bf06941a4068c1a20680198064c191 else 0xd943610d7c35e0d443500d3c34e0d343400cfc33d0cbc3260c943240c183050c103030c083010c002fe0bf02fb0be82f90b542d20b382cc0b202c50b002bd0ae82b70ad82b50acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa02a70a982a50a902a30a882a10a8029f0a7829d0a60296)) else (if page < 5 then (if page < 4 then 0x10e843910e043710d443310c442f10b042b107841b105840d103040b102840910203fc0fec3fa0fe43f80fdc3f60fd03f30fc83f10fc03dc0f683d90f603d70f583d50f4c3d00f243c40f0c3c10f003bf0ef83b90ee03b70ed839e0e743990e543940db436c0dac36a0da43680d9c366 else 0x143850d143050b14285091420507141450413f84ee13ac4ea13a44e813944e413884d813584cb13244bd12ec4b912e04b712d84b512c84b012bc4aa12a04a612884a0125c496124c48e12344891220486120c47d11f047b11e847911e047511d0473114444d113044a111044110f443b) else (if page < 6 then 0x17a85e9177c5de175c5d1173c5ca17205c216ec5b416cc5b216c45ad16b05aa16a45a8167859d164058b160057815b456b15a854d151854014fc53e14f453c14ec53a14e453814dc52c149c5231488521148051f147851d147051b14685191460517145851514505131448511144050f else 0x1c907231c846ef1bb86ed1ba86e81b9c6e61b946e41b886e01b546cc1b146bb1ac46a81a986a21a546831a0067c198065f197865d197065b196865919606571958653194864f193464c192c64a1924646190c63718c062e18a4628189c625188c61f186460d182860017e85f917c85ec))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x1fcc7ef1fb07e61f8c7e21f707da1f607d71f587d51f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f1c7c61f147c41f0c7c11ef87bc1eec7ba1ee47b51e5878f1e247881e107821dfc7781dc076a1d9c7661d7c75e1d5474b1d187431cf473b1ce07341cc47301ca87291ca07271c98725 else 0x23708db23688d923608d723588d523508d323488d023388cd23308cb22f08bb22d88ac22ac8aa226489522508932244890223c88d223088b2228888221c884220c88221cc87121bc861213c84620d082b20a4827209882520908222084820207c81a204c80e203080720087fc1fe47f5) else (if page < 10 then 0x26a89a9269499c266c99a266099726589952650993262097d25f097925dc97625d497025b496b25a896625949622584960257495c256c95a25609562550950253492e24b491e247091b2468919246091724589152450913243090523e88f623c48f023bc8ed23b08ea23908e123808df else 0x2920a472918a452910a432908a412900a3f28f8a3d28f0a3b28e8a3928e0a3728d8a3528cca3228c4a3028bca2c28aca2a28a4a28289ca10283ca0e2834a0c2828a092820a072818a05280c9ed27a89e827949e4278c9e227849e0277c9de27749dc27509ce27349c126f89b926c89b0)) else (if page < 13 then (if page < 12 then 0x2d10b422cf8ab62ad0ab22ac0aae2ab0aaa2aa0aa62a90aa22a78a9a2a60a962a48a902a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a822a00a7f29f8a7929e0a7729d8a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca66298ca622980a5d2970a5b2968a582944a4a else 0x3050c123040c0e3030c0a2fb0bea2fa0be62f90be22f80bde2f70bda2f60bd42f40bce2f30bca2f20bc62f10bc22f00bb92edcbb62ed4bb42eb0baa2ea4ba82e9cba52e90b802df8b7c2de8b782dd8b742dc8b702db8b6c2da8b682d90b622d84b5d2d60b562d50b522d40b4e2d30b4a) else (if page < 14 then 0x42b50a942990a54280c9e3270c9a3258c923240c8e3230c8a3220c863208c8031f8c7c31e0c7631d0c7231c0c6c31a8c683198c643188c5e3170c5a3160c563150c523138c4c3128c483118c443108c4030f8c3c30e8c3830d8c3430c8c3030acc29309cc25308cc21307cc1b3064c16 else 0x46d51af46a51a8469d1a5468119b4665197463518b462518045fd17d45ed17545c116e45b116345851604579158454914f452514344ed13444cd12d44991244465117443110b442910643fd0fe43f50f443c90f043a10e743910e243750d9434d0cf43290c543050bf42f10b842d90b0)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x4ab52a74a8d2a14a612974a512934a352874a152834a0527649d127249c126a499926449852604961253494525049312464909241490123948e1237488521f48752124845210483d20d482120148011fe47f11f647c11ee47b11e1477d1dd474d1d1473d1c747151c346e91b946e11b7 else (if page < 17 then 0x4e4d38a4e0937f4df937d4ddd3744dc93714dbd36a4d953634d713544d493474d193454d1133f4ce13374cd93354cc132c4ca93274c993224c7d31e4c713164c513104c213064c092fb4be52f84bd12ef4ba12e74b992e34b752d64b512d34b492cb4b192c44b092c04ae52b44ac52b0 else 0x523948b522148552114835209481520147f51f947d51f147b51e947951cd47251c547051bd46e51b546c51ad46a514144c511d4465115444510d43d50a54285099423507d41e507541b5069419505d411502d408501940150013ff4ff93ef4fb53eb4fa13ba4ed93b14ead3a44e71397)) else (if page < 20 then (if page < 19 then 0x544d511543950a54014ff53f94fd53f14f653d54f253b54ec53ad4ea53a54e453854df53594d4534d4c853014bf52f94bc52e54b852dd4b552d14b252c54b052bd4ae52b54ac52ad4aa52a54a8529d4a6528d4a1527949d527149b52694995261497525949552514935249491524148f else 0x58d962d589960458015fb57ad5ea57a55d357395ca57255c4569959c5659594564158e560157355c9571558155d556155655515525545550553d54d5529546551154154fd53e54e553754d153354c953154c152e54b152954a1526548d5225485520547d51e546d51954615165455514) else (if page < 21 then 0x5dc176c5d8575e5d617575d597555d3974b5d257475ce97395cd17125c3570b5c0d7015bf56f85bdd6f45bcd6f15bc16ef5bb96eb5ba96e15b756dc5b616cc5b296c95b196c15b016b65aa96a45a696985a3968a5a2167559a96695995658595d652592d647590963e58f163b58e1637 else 0x62d18aa6275897625987e61ed87861d187261bd86e61b186b61a9869618985f6169857615984e613583660d183260b582b6099823607581a606181560398015fd17f35fb57eb5fa57e55f757d25f417c75f117c35ef57bb5ee97b45ecd7ad5ea17a45e7d79e5e5178e5e297875e19772))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x6811a0367f99fc67e59f867dd9f667c99f167bd9ee67ad9e367899df67719d867219c566f59bb66c19ad668199c666d9976625987661197b65bd969658d962658595b653194b6519945651193b64e992e64b592c64a1927649991e6471917644590d641990063fd8f3634d8c662e98b8 else 0x6bbdaec6b95ae46b89adb6b65ad86b5dad66b4dad26b2dac96b11abc6aedab76ad9aa86a95aa16a71a9a6a5da956a4da916a3da8c6a2da8a6a11a7b69d9a7169c1a6e6995a636989a5a6965a53692da476919a45690da426901a3f68f9a3168b9a296899a206875a146849a116835a0a) else (if page < 25 then 0x7049c107035c097011c006ffdbfe6ff1be76f99be16f7dbdd6f45bd06f3dbca6ed1ba96e8db936e45b8f6e31b8b6e21b876e09b7a6dd5b736dc5b6f6db9b696d9db5e6d4db4e6d29b486d01b3f6cedb356cc9b316cc1b286c99b1e6c6db1a6c4db106c0db006bf5afc6be9af56bcdaf2 else 0x7301cbe72edcb872d9cb372c9cb072bdcaa72a5ca87299ca47289ca1727dc9e7275c9b7259c937241c8f7231c8a7225c887219c857211c8271f9c7871a5c687195c637189c61717dc5e7171c5a715dc527145c4f7139c4b7121c477115c4370fdc3e70e1c3670d5c3270c5c197061c15)) else (if page < 28 then (if page < 27 then 0x74e9d3974e1d3774d9d3474cdd3074bdd2e74b5d2c74add2a74a5d28749dd24748dd1e7471d197461d177459d157451d137445d10743dd0d7431d097421d07740dd027405d0073fdcfe73f1cf173c1cec73adce87389ce0737dcdd7371cdb7361cd37345ccf732dcca731dcc57311cc3 else 0x77adde17769dd87755dd47739dc8771ddc4770ddb776d9daf76b5dab7691da37681d9b7669d997661d927629d877615d7e75f5d7c75edd7a75e1d7675cdd7275c1d6f75a1d677595d64758dd617581d5f7579d5c7569d59755dd557551d527545d507539d4d7531d4a7515d44750dd41) else (if page < 29 then 0x7989e617965e587955e54794de517941e4a7925e48791de457911e437909e3e78f5e3a78e5e3078bde2e78b5e28789de267895e247885e20787de197859e14784de127841e0e7835e0b7829e08781de06780de027805e0077fddfe77f5dfc77eddfa77e5df877d5df277c5df077b5dec else 0x7cd9f297b89ed07b3dece7b2dec97b21ec67b15ec47b0dec17b01ebf7af5eba7addeb67ad5eb47acdeb17ac1eaf7ab9eac7aa1ea77a95ea47a85e9f7a79e9c7a69e997a5de967a55e927a45e907a3de8e7a35e8c7a2de867a05e7c79ede7479bde6d7999e63)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1914 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
noncomputable def s0 : Store4 := build4 6 seedValue

theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 58, refAt (1856+i.val)<7991 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1914) : refAt i<7991 := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := inPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := inPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := inPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := inPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2937, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<1914) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2937, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195557903563955681 266768834986968094 45536293502389118 252695824716466978) (.w4 102816940935420494 159111901926988750 99998690729989742 269063103442522786)) (.seq (.w4 267337849285318417 234827472212919698 118855869154926046 266768598755253262) (.w4 103515560392202830 202033520243971018 167832506581585390 168400610394578358))) (.seq (.seq (.w4 266804019359056926 110412070996612725 254242824644395582 44543421524148410) (.w4 118858484754089182 261985924946923830 62565980550009258 170504959689295554)) (.seq (.w4 99998690729988770 229016438399503274 69032629344994950 266349208032712214) (.w4 121811545316721002 207942652060567694 250445455245515298 195560046663633790)))) (.seq (.seq (.seq (.w4 89587578406638538 267758274994439538 154181747612914090 168400610394573594) (.w4 266768834986968094 63830795902880658 229021424911190158 266211292156857102)) (.seq (.w4 110410670824425082 2611771944665918 106475905056965390 48907774083012374) (.w4 202034104292283118 125472592866511642 45529503297769758 266772764794887642))) (.seq (.seq (.w4 27522307383561078 195561085983064138 89587578406638538 267758274994439538) (.w4 154181747612914090 168400610394573594 266768834986968094 58337800097666827)) (.seq (.w4 161359041779403842 250448693537608162 48907774051945322 167834310573626094) (.seq (.w4 268882023220710894 44514564943844018 267759404635980426 37089467360416170) (.w4 207560752090782998 100136473258690017 31882506513357246 33003815144332750)))))) (.seq (.seq (.seq (.seq (.w4 38357925571919946 118858871329195538 43700255040936146 154604857716311262) (.w4 265931127235219818 174027219524062078 202034104292281218 48907774053391798)) (.seq (.w4 53270649069700962 267758274994177386 99998690729988770 39344269134072746) (.w4 37092396277761258 27381647062539542 168397260470950418 50179001682594666))) (.seq (.seq (.w4 159530798604422210 52707681935885886 32551633417078114 29210538613866502) (.w4 162768993492475166 100419245275809362 57775898165971818 45533780881376626)) (.seq (.w4 234821334720257498 174170688556177162 54682482245180830 261984193951894834) (.w4 267758511405339314 154181747644764586 44586766473169690 44546664209652033)))) (.seq (.seq (.seq (.w4 261987973530064650 34662940606927274 180785492156287882 34979607543355914) (.w4 493309230121922 41596124771581954 157277779103384110 154604844829446454)) (.seq (.w4 178249996954833266 167837621837174382 155452727207333358 261983524063874426) (.w4 180778568701091275 71388840139274 154604930613969818 45531783772445974))) (.seq (.seq (.w4 44583759997112642 183030849560053301 77055550890247614 52288832478055190) (.w4 48907774053385790 100276935819593098 72129927791282319 16961974865562870)) (.seq (.w4 154884924002730450 262656924555088174 207802421304558830 22594854649399234) (.seq (.w4 250444132295712022 4012373724928579 99573308465417422 106749795257358914) (.w4 102811915916740750 195560050958998918 66499955794708030 169382770634589570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22592071447810754 250444024902786326 202033520243971018 167832506581585390) (.w4 50320868955758006 5422029098916710 200621304701190742 268323187935084930)) (.seq (.w4 261281593157028730 154604930804941442 202034104205909270 48907774051950006) (.w4 125472592866644718 268880361017905438 207521131146711758 73119044982641066))) (.seq (.seq (.w4 56933199714391822 29206406876301506 246789037778733942 92675638234121114) (.w4 157137041477279186 265931479562259238 202034104292282870 79307058644852150)) (.seq (.w4 49049851571538418 167837626197804398 105063586775109102 169101261294472102) (.w4 44546569815006466 268883827156651386 352842479340107 246786563827761982)))) (.seq (.seq (.seq (.w4 169385210184664698 54678250615706310 44546243396700150 178252144575974182) (.w4 49048778025145966 167837626197804398 160091944722042350 207522282153516290)) (.seq (.w4 5245301001356558 31884572368110730 56930064335177182 23014215145817618) (.w4 250445425082696330 37619312625655062 119142481057218562 110691698944313334))) (.seq (.seq (.w4 493584262693694 92678790954163134 261284032877233394 121391252856967878) (.w4 100424403518953226 178252144586726350 49048778025145966 159111901919774062)) (.seq (.w4 99998690729988770 16544813193797083 234824216649466242 105204216835411218) (.seq (.w4 236793738388375562 174027211027450402 95920765360477622 234124042502079858) (.w4 159529669146905450 49189257639041998 202033520243970798 99998690729988770)))))) (.seq (.seq (.seq (.seq (.w4 29211178747860747 24700010344055342 78886560055105342 261282516608157198) (.w4 118859717389260558 178249996955619698 49049748512382390 227646025106392430)) (.seq (.w4 250447229124152718 170504968279492782 125472592805436858 121950479009517854) (.w4 204955877043147178 267337199767357446 226383416206885250 204987778910192174))) (.seq (.seq (.w4 122096104191100226 102816730558437886 178249997021156174 49049941961283182) (.w4 167837626197804398 268882023220710894 95461535628204622 185811455446158006)) (.seq (.w4 47366318845264138 106749795171896758 119141450066500918 123644830820670778) (.seq (.w4 155029574194107058 159533938365632826 174027210879863658 267618499699217846) (.w4 78181167328201382 267758274994701690 154181747612914090 110379709496101658))))) (.seq (.seq (.seq (.w4 121810076672394046 121950771008570122 104784066083621578 233843344957315658) (.w4 234120537975228414 159533938365631270 103520538121802170 178249997021156174)) (.seq (.w4 95914361647470190 49612552408597874 49189257639036286 167834310573626094) (.w4 268882023220710894 105209309740111626 71995233348688402 254388149245778246))) (.seq (.seq (.w4 84796722838837002 49333796262709926 49193720082924930 170508906764109182) (.w4 99999107413122490 159111373623594478 103520589714362806 102952906786772407)) (.seq (.w4 215828409682008895 32445843201786410 2322364001092430 124910669272383490) (.seq (.w4 154745990372203770 157138192634153754 159674675715054542 195562228441619846) (.w4 174061944279735734 268920742435297041 0 0))))))))
def a0 : List (Nat × Nat) := [(1477,149915694025834065078788241),(547,4315522265007926883313635720759803923898875912),(1906,2687542001396545056092804496088529973253767187),(1856,2535553769543322502209440198139923),(1456,154147450948359176561582239),(648,10344660323756022434361224088739966),(1389,927854229689991187),(1743,8634008581575199490067),(1236,5664717346693852137823882331036539136969539603),(1910,1961806830819998555657731545743558060713829135364084891667)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191762788624178649 6404283744846746 112246343908524098 155027065902009466) (.w4 245383806175482218 159106868308546998 265678613376832339 191762788624177141)) (.seq (.w4 99571968460129178 85646958679490562 112945264041068770 181204964577052758) (.w4 49329969363617894 167834765678938738 155027052948164910 154181747602952554))) (.seq (.seq (.w4 171775342398872854 159106868287839614 195557070238195126 102111007176692563) (.w4 191757978418878050 85638763833918362 261985924918744670 102816223766449022)) (.seq (.w4 159674847601562026 4292597635978066 99573304167697338 232992683844245978) (.w4 80855828205470054 101268265867876194 62281494863224086 12603041490241082)))) (.seq (.seq (.seq (.w4 211852142968507202 211918610668783558 211886127729548581 6544424406027022) (.w4 70375187087446 207799629575946930 154464124520173870 102957588305873702)) (.seq (.w4 159106868287839614 191372672680793526 209910129287435713 4295914336749570) (.w4 105626893070440866 111963215552908046 20900146337617798 261990477645941590))) (.seq (.seq (.w4 245380967213503246 105065390613536182 158825367494920314 111786590287763866) (.w4 196120806041388758 100281299557356006 49612724223673914 158825702393186690)) (.seq (.w4 94651761423225242 245383917842665774 159674847567612778 48486935982052178) (.seq (.w4 171632418772161490 167834160117257654 261036286301473411 56086648688022845) (.w4 79447791839020778 112944276275136710 174026845781169434 265645061001251458)))))) (.seq (.seq (.seq (.seq (.w4 159674847567616830 195562855653507714 94689140605913962 101409437092873657) (.w4 207805144345677018 4996909054498222 261280742712085590 119557993404105262)) (.seq (.w4 167834658393621870 168537847559031578 267617189796715902 260998361568317882) (.w4 250445498184048006 264486236880706838 204563711102620978 23860985200056082))) (.seq (.seq (.w4 261279149381058702 158825681092936238 168537886258958746 267617189796715902) (.w4 260998361568317882 250445498184048006 264626974369062166 261990477562188942)) (.seq (.w4 212554632119652794 50315784634435186 5562663579228758 70388316177322) (.seq (.w4 261990477489963702 56229482154236734 125472674267202930 99999785933279518) (.w4 159672648645415586 114214551428171955 16255680437226754 207799612468822606))))) (.seq (.seq (.seq (.w4 72131577175279794 101264013799003174 22593222570089854 250445498249583866) (.w4 174025016143322390 159672648645416218 65514793376220622 167834658261632354)) (.seq (.w4 111150483146477038 100276351678617029 111786289704669486 13440814591710514) (.w4 265931479562263902 211008753029419418 211074185738651586 262692481282409125))) (.seq (.seq (.w4 111115586590147158 261000560682538022 265650124855385038 195559595626011454) (.w4 201433419796520374 197668686500660462 124908315564638850 170509267541365918)) (.seq (.w4 154464102994743970 201503989325303278 160938216514853077 49048893810739654) (.seq (.w4 162060697530074858 125470522599347154 171775342398869790 194569682976281055) (.w4 5843232243782110 237080259960570410 192459428102736726 229753956398732618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 13582321039251854 112945264041465330 201470553009230410 261985924948758890) (.w4 168960523860123014 245383917796135622 267618302112893802 178918681479287226)) (.seq (.w4 237216612294526422 5421509319787054 56232110578931270 22593905474077058) (.w4 48911944528627058 167834254648481050 154604844828658458 261990477611339246))) (.seq (.seq (.w4 159106868287839614 94650833808594358 58061319062918750 5424245377141622) (.w4 13584506963827086 112661048939715518 94652109331303546 159674675853991294)) (.seq (.w4 102816902306011966 22876843975610794 102107163301580102 201752921287362810) (.w4 49050014806248062 170509267541364190 154181747549737634 168537886245592342)))) (.seq (.seq (.seq (.w4 159106868308548414 32447951966344411 80893666909291342 94684570548772305) (.w4 84655980999021485 48485570170129010 217516361764636574 159529007604893686)) (.seq (.w4 164738472287343034 32266168436721274 32442458767557482 68753151427150670) (.w4 250447156005375014 168958513966685462 267618302193242822 112949941304101738))) (.seq (.seq (.w4 112104030272128931 73396792852940662 84690576862021678 63123987140381801) (.w4 20058503533528854 99573678030395306 154743134238868842 213184724069585206)) (.seq (.w4 173038230209366109 105625059300410826 6266230676069534 213149509632067546) (.seq (.w4 155027065918524278 100277790569995654 195978745721586586 6408965464719502) (.w4 267619822471282690 112246142193175402 112944834519566242 84696890550719706)))))) (.seq (.seq (.seq (.seq (.w4 105623706398297189 111819351384850826 73397716241942482 32301304520578986) (.w4 45951728503429774 195978745848727910 6403991689561166 112241035328946318)) (.seq (.w4 261990477612257582 168960098658360710 102816902352409286 68752593176695210) (.w4 187817625012996482 218321613489905022 73819658120660854 48486326122515058))) (.seq (.seq (.w4 102389587292395498 94120310675804746 1624934504663993 211495874209319694) (.w4 261986057958260833 74069609206059726 59045937128213150 213113892513712934)) (.seq (.w4 78995369834780538 160517039024573086 211882215188924130 492712402685034) (.seq (.w4 167832326231883930 267619822531840794 158543110800214890 85641761852297634) (.w4 265926931024250802 111783622618845622 211498107644217046 213147134455644281))))) (.seq (.seq (.seq (.w4 62282791787102382 80014182181307746 70442336382421878 68753323304617906) (.w4 187817625012996482 155025395141776034 159533586088660462 195562228505058694)) (.seq (.w4 265646864826965430 185177298243589339 179936411519751797 29210512986672102) (.w4 268597498703844682 250446009276236426 102816223763041086 187815567879508394))) (.seq (.seq (.w4 159672648645416218 49048872313882354 125472592776070510 202140392832700702) (.w4 58759776210458250 63122870301557346 188102630582192522 6544531584126170)) (.seq (.w4 70375186963754 191755817904440226 187393625978372926 59749237917288438) (.seq (.w4 49048494366328898 170509267541362014 155025395141776034 250447065781834026) (.w4 155449428772850494 102816902306011966 45536684329079210 188454106))))))))
def a1 : List (Nat × Nat) := [(398,404099084969976084508543782252006146897796302131920915),(1638,1059748007815541971132552052755),(1505,42041622560120915266997564476196487187),(1854,596749667930984224276815020051),(1359,990414600903499124643413098515),(1289,38388006895672204076490771),(1879,40047212621831600779368452536467193875),(1499,596749668410725682533137481747),(1887,7564029831174869483539),(574,10466040305614598414824665910575123),(672,155353830743431832052031507),(1259,5760801072873211631620648606081043),(1514,673488650411387246426301030412),(500,42041723952361590222606838389019910286),(1502,129363770408734462140842003),(1334,72845344368876957599006739),(1315,990424876846811391879984423057),(1437,72845344526504593824415763)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 180221511570364857 493365072298978 9078184343699990 154464128815796598) (.w4 22874585795465514 213610840668281275 213111981402295413 214842865015917326)) (.seq (.w4 7814042374309806 4012008586677110 58342206780801026 159533938365631526) (.w4 245380980100500334 159106868308546998 202315871187049854 111958718737586139))) (.seq (.seq (.w4 63122870228813446 71712727673932170 94646160639855722 70375186963754) (.w4 191755817904440226 45534751698518846 245383806262383834 159106868308546998)) (.seq (.w4 201717738140273502 191761504506940298 169241985885733934 119557194540160631) (.w4 13727482304305115 191761654949021250 201609602577142218 71707865762960406)))) (.seq (.seq (.seq (.w4 202310141858351954 94507540647449678 124343067801093582 170509267541364190) (.w4 154464102994743970 101268265909554670 171778220027092246 102816902306011966)) (.seq (.w4 187822285058806186 12884534766638103 201645074597090958 154326277403647277) (.w4 265931127235219750 70461181856638 33008793155208238 29911503052275730))) (.seq (.seq (.w4 46238417500569606 180921488096953366 168960519716148442 159111897648143166) (.w4 160691822756437270 101407813641109601 231166923193650106 48485965411060842)) (.seq (.w4 69319193811687402 94646096215607286 37648448513703954 112661482605450850) (.seq (.w4 180922879709351050 159533938365631270 169241986013273478 102816902306011966) (.w4 180958957534122410 214842963602244653 54400757074201926 23015482146228214)))))) (.seq (.seq (.seq (.seq (.w4 103377305390091558 191755800748950334 492746596096598 124343067990754922) (.w4 167834658393621870 100420903195052826 159674675715054542 169101248463576454)) (.seq (.w4 102816902306011966 45534309364208042 71516723844118 112241035350186534) (.w4 68471667914086951 71707410524472914 29206368390155090 232152338989779834))) (.seq (.seq (.w4 492746596095426 45533480293047230 100424304867218454 103520538270047182) (.w4 195562228502696642 265682049199054262 124910656322341549 190067487855678554)) (.seq (.w4 125470522599346926 223673189951934750 49049336318068822 236793755562345850) (.seq (.w4 159529364059654658 219058361349802278 154886405575738470 101721122968899898) (.w4 177259796686898069 33003153648321406 230887814758465554 157138196930822790))))) (.seq (.seq (.seq (.w4 168536284170488614 101403875220853442 8095598985677274 245380975892826794) (.w4 261988076729207658 87189818442583142 230459116881250426 112944447998074246)) (.seq (.w4 267618302212118098 95778618130275278 112244694708323690 112944349189709174) (.w4 159533586132307086 265647977287589302 71990178302041463 124344085910459550))) (.seq (.seq (.w4 190070919554469342 154464102994743970 159674323577015790 267618302193240958) (.w4 265368641192921962 33003871095917387 38350967724901230 262969116018672686)) (.seq (.w4 261985899178955118 169241990307842926 82409833273035914 265363972648537230) (.seq (.w4 267618302193245566 101685972906742186 210615186977363555 38076017021327203) (.w4 30047455911805878 30087802991477582 32305780008485729 157138196814955566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103520418000210726 32863369650018351 30476823822014398 217791265406124982) (.w4 210617063703256310 156855270163417054 261985899178955118 169101248527010670)) (.seq (.w4 263252901605216970 112668002428061990 195562228592614774 102811894340197814) (.w4 208925348200942410 33706639215887530 155167811964703102 112063147593503018))) (.seq (.seq (.w4 5559824609777602 38350967724905930 59040297834710062 9078180245867450) (.w4 155167811964698990 265931479422538026 169241986012483906 82409833273034750)) (.seq (.w4 195562228592348290 102811894340197814 100283567309265870 177297154174031918) (.w4 211460341937014509 195979991278884758 169377689646858338 105631127972025026)))) (.seq (.seq (.seq (.w4 32299431835369923 38070489183229894 5277670846038138 103517158031163546) (.w4 13727065675207374 61537646342242570 48771026593975054 212450301815226934)) (.seq (.w4 5846586563430262 30892898777111050 13722388298531338 231163482924846010) (.w4 156996093661875306 102957467907068274 96759220267979162 250444875476831354))) (.seq (.seq (.w4 159111897648143166 265645460372654974 201607901725527178 100278563814182018) (.w4 80015156101748782 78041361963225598 95773357668112050 215118739221186470)) (.seq (.w4 217794375018813394 71993377878641798 112662874376965242 101687862701264010) (.seq (.w4 159533586038201718 195562228505054078 265646864826965430 196259782595878263) (.w4 186548140073227810 261000792516136262 94792241160587970 157276804156036326)))))) (.seq (.seq (.seq (.seq (.w4 154464128815796514 168537886344548650 265365389850254142 183313093441688198) (.w4 267618134611795326 95918566404460986 167834658262156658 167023266023542254)) (.seq (.w4 233414080095912841 71992922786168846 263257497287984146 82406895526544698) (.w4 157279943741215834 154464102994743970 125472266345976106 261990477561270558))) (.seq (.seq (.w4 155447697753444794 169241990307844790 102816902306011966 167028312713925034) (.w4 261284818814176293 112238432599474734 168541137531638070 82409897636994354)) (.seq (.w4 250450467434597518 159111897648143166 24109269657127806 16959028429651978) (.seq (.w4 58057630693529026 21046699160569786 245378875603224074 47361366877871542) (.w4 230600133526625654 92959204913254862 75088395765089650 214555789274454230))))) (.seq (.seq (.seq (.w4 102816700503755602 82408832486147526 265645460358110158 166990057440479354) (.w4 159531911067667226 32582044967804163 29203675405293922 260999117654792310)) (.seq (.w4 245383926521467174 159106868308546998 232119277506076022 634325896725346) (.w4 262969270466445850 157138196929253686 168958513952262950 20203824669070022))) (.seq (.seq (.w4 18507526432328822 31040091573126306 17909793651757366 211666934367394) (.w4 32300243597852674 192177944468718434 9078184425095530 155027143248254094)) (.seq (.w4 157138196928729402 102952631924362022 245380971508077238 265365389850254774) (.seq (.w4 52008470037596454 113090687448843618 166988455413357950 30470682018747735) (.w4 208633878 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1646,318535202565075929346204851359996562481171),(1517,596749668410752704130901704723),(55,318535203295247641042774309109880309784595),(1437,702427216434600657664693565408569370992672),(1526,155355933775839026370437139),(1887,923307749109137427),(1428,4888640132987913189937780322435091),(682,2843689419945027537607630474339777037182877715),(1496,42041176309965387941889047487361294364),(213,12876336310342488793107),(214,30907106792650524196067211342086750227),(1885,923306099841695763),(1186,923326990562623507),(1856,8892253987011240919059),(220,7119586322358160377606969063981075),(1365,72845344634607477555724307),(1591,400366501343983194770253195343066353354918261732671518)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9640734877096157 29203649670224226 154462818885376118 261985899178955118) (.w4 168537886192765822 267619822540624578 82409897741060970 250450467434597518)) (.seq (.w4 21610219396896182 49049108690966646 101403286725528682 235245419913743290) (.w4 75793964479219798 192180152252826986 48486790138497746 104218440228084118))) (.seq (.seq (.w4 159530798655146778 164741328440597894 265647105354696998 232113633945656270) (.w4 493536870073186 47084715035399354 113085086667967618 169244936745194122)) (.seq (.w4 155449699269153478 103518390638287678 157138196928729462 159111725900565286) (.w4 123467930839747434 173887078999069362 234966268435043146 89584284126746222)))) (.seq (.seq (.seq (.w4 49612552408597874 125472592776070526 193763517609611550 190074072076848605) (.w4 102813608064387950 170504959689296510 99998690729988770 58478090763277699)) (.seq (.w4 19495653375804822 79591905358713510 64394733661948758 121808800939837442) (.w4 78888256532318942 167973819502889522 102108155223805166 22596525193233046))) (.seq (.seq (.w4 157140636338816294 49049434993919550 49330875733181806 159533586103862646) (.w4 202034104328980694 167832506581585390 195560652310905878 102815880165662134)) (.seq (.w4 55631619537833354 200941318467159566 34276207712081793 170931690527720726) (.seq (.w4 61574564657040538 49049898820634330 48344806921930094 154181747612914414) (.w4 61611346729175834 100136602206934181 57211981646597394 93523245883131474)))))) (.seq (.seq (.seq (.seq (.w4 256497583729216090 13722749225473614 106470450624135242 167972002912471790) (.w4 100420924771077514 56232742034410302 60870726876072574 48767165405791602)) (.seq (.w4 49330875733181798 79591918243612022 103658599900453398 49612552551207502) (.w4 125472592776070526 36807725938446622 267618302145141266 231834766075957674))) (.seq (.seq (.w4 158408227215180202 189363624210271546 44262109767474022 23292425866249310) (.w4 38357977111003154 46373691982677038 157281373998612866 100420993418727722)) (.seq (.w4 195557877637651406 159110896772909994 155449725038435606 78468680136889030) (.w4 71766760689074 119134982075129302 195561910766869782 169382706312190482)))) (.seq (.seq (.seq (.w4 69319566595691206 83252699175132630 123504595707824878 84093533513519794) (.w4 193727182138705266 48626290502736454 49189257639041298 234963665761803214)) (.seq (.w4 103658599897961910 84802503802557006 167834658262680962 159669732256976366) (.w4 123504651602268663 225818606648892226 234968458962735694 159530798744540782))) (.seq (.seq (.w4 95918566420451770 49612552408597874 48626290502731134 170504968279492782) (.w4 99998690729988770 13588179339612663 189229655722494806 182894265404692070)) (.seq (.w4 250447074398636970 94513339015301950 48907774081566830 171774809791206126) (.seq (.w4 190069772775660350 80436347391773466 195562907045928306 179936148594068330) (.w4 203579725508842898 76211804706116698 190074072040541662 193730089881901886))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170504959689296214 154181747549737634 159671536243645390 161818895342832490) (.w4 230601598135894113 62419380551223390 209770714696717110 195978750151952722)) (.seq (.w4 261985924806148238 112524778206073270 85641216309004566 112947802462948070) (.w4 161785914287398138 231626364450836906 54396518929205121 250445699917613002))) (.seq (.seq (.w4 159107164560101794 261983524066364554 194434287357102930 48767019492509898) (.w4 167832016889780042 171634072302848794 4292597621562810 211880454167920654)) (.seq (.w4 58905362891216322 186130854071831482 73257183417746 154467358507866550) (.w4 102813608032541974 168960524012952966 76216992914934910 85641216386211258)))) (.seq (.seq (.seq (.w4 112947802462948070 185146669801378294 29766878796388278 73407437275318) (.w4 94648265217738846 79166325451985718 221734474930263882 261987630050515382)) (.seq (.w4 112527737376543158 267755397554047254 195561317887054250 231623658630875522) (.w4 221591860677774437 220754827254500010 58900444955614458 87193331734087318))) (.seq (.seq (.w4 85641757619588238 102813608032541974 81842283554217350 159111901831961550) (.w4 161784320712050926 232709519753450934 43842925424217126 33426504339751782)) (.seq (.w4 37647280285352814 197666216902591106 154464103048088698 100420993418727722) (.seq (.w4 155449695064492862 81842283462333110 267760714672445422 112661482660237738) (.w4 213049368230168962 209770731861772733 59323855844739418 101263829099026342)))))) (.seq (.seq (.seq (.seq (.w4 267620449596939542 76216992914936390 112944289127144890 85642199967668206) (.w4 54541223983288822 83810662566926134 99999107393587538 159530648304292210)) (.seq (.w4 171631821694109974 215542412059418042 29484505985619879 22307486971008458) (.w4 155167811964701814 261987630050513194 112524765308193642 213012912597829870))) (.seq (.seq (.w4 195558186934275214 161782456739240910 261145116338850139 58901862323001030) (.w4 186131257630197098 101966515852875730 112527737429363034 171631821694109974)) (.seq (.w4 220331115852668346 112946857474725798 154464249163748790 102107299516879350) (.w4 195977852527902890 154741020923986766 112522759559778614 74525214009137270)))) (.seq (.seq (.seq (.w4 49612900344072714 48771920041806174 48489513050769746 80433285126490446) (.w4 171632418772158582 81843971370716654 112944783048383930 112381081509631982)) (.seq (.w4 164595943871023450 86064385434817014 112944950422607710 493743197296479) (.w4 195979196660255554 22732525513279314 9365466115938734 70929268546058))) (.seq (.seq (.w4 178530509851788110 90425865729934958 112241022638688326 48767053760628066) (.w4 84374703474936010 59327493675223378 220327108662855678 164595943727765414)) (.seq (.w4 80436712387447938 112950005656651894 167834392033433582 154464128815794970) (.seq (.w4 100420903195054450 159530798755290062 200309568622501254 263537224139212178) (.w4 250445425041938794 56232742087233962 48907774053386582 213223610))))))))
def a3 : List (Nat × Nat) := [(1389,112706451669011),(1376,72846414631334896221290515),(1427,4594297913210844583904121408568590741186773011),(437,3840243764788754774378466378608852232263748998689794746458698326734628321257087762451),(1734,4884198076208599750017117838225692668704587795),(562,5363673622892478393358032199409655719002226707),(1513,631425892157533809875742359571),(1495,691496310051768803697355531091904246816787),(1149,112708263608339),(1626,27119451980325886171715287818607233487260535767383567319171091)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76914512752613737 6270289520925035 154740939319607974 209311901741158710) (.w4 24564835669443738 13446260794659690 154604844828524618 9788971383983014)) (.seq (.w4 21181062864503130 161779136729517122 24597013807694466 192602450566908097) (.w4 266632353758774494 44262689658707274 110409206009495554 100420993344149866))) (.seq (.seq (.w4 84092133248933254 78603379793266894 202035555854124386 78184380034912930) (.w4 159528994670839162 105066503133137110 261983524133733406 45677030990743058)) (.seq (.w4 250447216084586998 50315436859230347 21040901008854082 13589326095911766) (.w4 252838525001865746 161785385979413778 159109698661583062 261985972265092126)))) (.seq (.seq (.seq (.w4 41594278123183123 117727302032097854 71707943004998962 110410223967607726) (.w4 261985899177120054 104927913005355434 250444170910828094 19042355059033354)) (.seq (.w4 20342955848040470 154181545614443678 35856077201150262 35819879123191377) (.w4 59328017536981934 261985899268087202 57777676282432362 234968128129795442))) (.seq (.seq (.w4 167835620437464502 49330875666468334 159528994858272118 180778568701090835) (.w4 33426504280119818 21181062864503662 22589760847809610 154604930804947738)) (.seq (.w4 250445425133818222 195557877691522326 155449694914679286 98870480211450651) (.seq (.w4 118009086388145586 44832421294838898 249879425612317562 266910457213289494) (.w4 168397573967780634 157138196882594834 161785858449148710 48907774053386582)))))) (.seq (.seq (.seq (.seq (.w4 236651596396693346 225814784022743122 154181747612915310 250443861665319086) (.w4 234963665761798938 115025429489063350 226942569473973362 263956129434764946)) (.seq (.w4 78186566134729578 79591918056179066 118853408246143510 103660876196157122) (.w4 49612552516604750 49049941860746622 48767827005605230 202034104268948838))) (.seq (.seq (.w4 167832506581585390 161782598558227894 36951749005449523 226946366138549566) (.w4 261990065171661358 118855946607727094 103660876196157122 49612552516604750)) (.seq (.w4 49049941860746622 48767827005605230 202034104268948838 167832506581585390) (.w4 234156851944955318 71989035713370457 95915164670827006 74949934582269298)))) (.seq (.seq (.seq (.w4 234968128129533290 49330875671057846 252839766409020790 49612552516602754) (.w4 202034104258856318 125472592776076726 200593251123400990 263960325576000830)) (.seq (.w4 70521445353098 236932242416801226 154604866304151926 48626290583608598) (.w4 225814792612940118 202033520176732694 78184380034912930 100001628416574842))) (.seq (.seq (.w4 169100836208054710 228318622292446522 236933758577216214 234121950922610370) (.w4 225818606594759698 234968458962735694 159530798744540782 84096617398604218)) (.seq (.w4 84795829280901798 48767826831279490 49189257639036262 154181747612914414) (.seq (.w4 30611740714044186 33848325916660754 19069944705122326 41593710999962138) (.w4 154604866304151926 161780807469961582 81843705167679810 195562907045928306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22591573307362154 179936410428480790 200342166215265254 80577857868601046) (.w4 159533938225907326 57775305265192326 48486463523194226 154181747615401310)) (.seq (.w4 159671802380752154 81843705167680206 102957566668774350 202031802189815222) (.w4 180778568701085939 33426504280119818 156997386428416878 161785738039595378))) (.seq (.seq (.w4 81843705167679810 195562907045928306 185037819241499498 80579696083664961) (.w4 71517832023502 22589326917571722 245380748256419194 190071645381397354)) (.seq (.w4 154464266359608942 125472592760998682 19639001275011358 13585885794337402) (.w4 114175747414760726 237213567161668758 246220401255449214 186555024795959898)))) (.seq (.seq (.seq (.w4 104078334069380282 72274243100021966 47224438952365382 265508820358070658) (.w4 154464103048090782 261985925035659562 49049941760741878 49470741194802542)) (.seq (.w4 155449261141988078 245380975803044534 167130859256484266 159671802380752154) (.w4 267615476123240566 167167117315347894 114212047426098821 45253723213857226))) (.seq (.seq (.w4 200063959835544870 115756736681548374 119563052841238530 261985899176464674) (.w4 49048777926581638 48486845790750062 154181747615401310 99999785977977662)) (.seq (.w4 59323349013959330 202031806549660302 250445498184048054 69033664399707463) (.seq (.w4 249601206383348954 187923003113147134 184160696602395278 186130772249479930) (.w4 497471058674938 182889489484420470 119558684743503310 156997382130699178)))))) (.seq (.seq (.seq (.seq (.w4 261985924895936882 48344807016963462 75930441259354178 48907774081566314) (.w4 171634072302850798 167832506615010066 159111219018666426 167127577821645078)) (.seq (.w4 267618499629096306 119599323719996854 167129416183125081 102955273332265466) (.w4 48907774088910446 125470522599346926 102813608117211422 23403774120500662))) (.seq (.seq (.w4 76217422531986006 31458254065965038 37653310521541286 45670004485849090) (.w4 112523051720839670 31496178689053098 31461552438444097 22589760770211842)) (.seq (.w4 161780880582054182 202032094213643706 209771024032498559 4999150887704002) (.w4 265785205627882626 265928352836815990 112524765308195318 215541789374220566)))) (.seq (.seq (.seq (.w4 112383740161627574 265824096585976974 160377104721578469 209634388087998090) (.w4 230464665984243522 159529123564685742 76211847572689586 113087427603404782)) (.seq (.w4 11470120507185559 105631570291661270 58478232627910774 154604844831409802) (.w4 215547630445206806 169241986012483906 230461075347147902 75789699510635170))) (.seq (.seq (.w4 159529054954390890 72273555980358414 195555700100242818 202032094298709382) (.w4 17525108565709302 66219739401620614 23152001976568946 54401763040368198)) (.seq (.w4 47224439124067922 95778893939671426 66360038677613038 72275247993521766) (.seq (.w4 31458279901170514 154604844831411322 265928352836815654 112524473253433846) (.w4 250448328586103062 159109896260621070 62419955939316127 61892460920379550))))))))
def a4 : List (Nat × Nat) := [(16,85738370100960865508867705234413297683),(254,33234472739760214097152477130861551635),(1314,1272664929860277580452459708435),(572,475406758186741941892217569299),(1435,112710813745171),(1127,112712827011091),(439,180359169691821443841396311276637552534922516734124076)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20343570104256221 85922163138958562 154464124520568758 155449402906710518) (.w4 250444858156585654 267759039653808246 202032077033378218 216813576230439307)) (.seq (.w4 112661482604664778 70564200253834 94646199310943390 156997386428419190) (.w4 102816730418712946 112524761019129270 250448328586103062 85960276661706170))) (.seq (.seq (.w4 69035150401673605 68611202940996438 224830519412852082 249600364500554238) (.w4 167832476579730458 161780945006562074 81843876885893538 101967516666366070)) (.seq (.w4 215400205622117830 215544306047059958 202036835857929654 265931127235219882) (.w4 13725127462324618 168962027158837670 231060627072684746 185000130869529713)))) (.seq (.seq (.seq (.w4 195984002758672386 45395465709486234 71707337412379670 261985899112631122) (.w4 81842283455651206 158683328597532090 250448328573523950 159110132429523339)) (.seq (.w4 209810988579099062 103237671498881401 161782456793764890 81842283461939522) (.w4 59325707051665526 85923687738055630 195560905696022942 62136887531968323))) (.seq (.seq (.w4 73542314856876126 212021646922811442 54538682488263906 178527241367130678) (.w4 74523259690223214 74662717259057566 84515419455817090 167835848000735582)) (.seq (.w4 155167811911356718 100420903195054374 267615471729971638 171631692924783526) (.seq (.w4 173039402732161886 85923687738054474 215541961087452822 267761187118848974) (.w4 195977525919288438 159109896116043930 22735634971525655 100416363480285718)))))) (.seq (.seq (.seq (.seq (.w4 81842283552644374 215541273893084602 85923687714198966 202032089918282702) (.w4 41728950944956951 186693778227397642 493365072298978 154464193200456214)) (.seq (.w4 102816730471534890 155449694967504310 112524786795614902 209771887230782350) (.w4 81843692109499094 265929452337698798 85923687795334586 102107299687667310))) (.seq (.seq (.w4 6831748932765174 112524352990675098 56790112798575454 101970858036495974) (.w4 220331180283335438 215400205622121498 100421066342210998 97603773966261638)) (.seq (.w4 81843692134272142 267760714672445422 181100128710627754 37509953092654177) (.w4 186695435900229566 181058793833038906 48485965339498538 87190312406685674)))) (.seq (.seq (.seq (.w4 71990204048935822 158683328529370254 168960519544965238 215547634736239286) (.w4 202033502962650238 159534058573599222 100420916109578666 106437582346984398)) (.seq (.w4 252132982117178442 234968617738771414 236656445549383034 99997707178544470) (.w4 199925245246639598 48344806935957930 78181158738004050 204534532110222714))) (.seq (.seq (.w4 37084407664156054 634062991229790 215824681463387946 187253927736445658) (.w4 50737653464894478 19495657758460886 110550222916356470 154747987466980770)) (.seq (.w4 52288832617779510 172479046969002482 187294407731776390 241161810373312617) (.seq (.w4 37085253749506430 261986212663460606 106750117387343863 229472674636431366) (.w4 215821825321802082 159565875753190026 63264239152465897 97748235211704930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241154547533941850 30331722696170942 107739694879409182 89582295511796830) (.w4 261983532602296306 97744884042666310 216671730706484658 3026227536660854)) (.seq (.w4 70375301647378 6549440885232362 19499119525298358 99855036908634938) (.w4 101268265859486134 172479046969002482 155593288479738758 29069649764783306))) (.seq (.seq (.w4 71568687275901790 31847572364793034 266487145021243522 13441270051970450) (.w4 108580104018264138 261989953593740246 97744905517502890 85217410494958570)) (.seq (.w4 104782339386181826 44684962194980938 103235704385241850 157563793908630462) (.w4 168674702314636126 79310370163200374 103797078183184882 107774480038429322)))) (.seq (.seq (.seq (.w4 28221540772289985 166284063444635058 91552336852617410 107738316269227026) (.w4 54537552760735730 250447155880596682 104218843947670806 43807832282436382)) (.seq (.w4 353125810247966 37085253893817278 119134973379941050 157277431145106742) (.w4 159111725813666090 244358753124813738 159107465162981930 97742720501587395))) (.seq (.seq (.w4 166281752744231574 80293144535436310 268036210926749298 33706639220998334) (.w4 168676673749455230 124063736114905730 107738281922334122 172481293290769286)) (.seq (.w4 254810451950375342 250447156003279222 79310430334950678 84795829280901618) (.seq (.w4 49330875568948610 125472592776070518 107772912224506142 19492552544819933) (.w4 110411808848943834 118860031097640334 261986556275526998 48486347661710898)))))) (.seq (.seq (.seq (.seq (.w4 48626290502731102 170504968279492782 99998690729988770 196259782595872747) (.w4 155585982737225014 119841370901254842 216387657294482798 172197176918741502)) (.seq (.w4 58478232511779590 155027143149685630 261990477611733306 49049581082973746) (.w4 49189257639036270 154181747612914414 50038483296422682 248055486247798534))) (.seq (.seq (.w4 60870873070635838 167834658262156658 120122498029129198 117728521819821211) (.w4 250443080120994638 115023797346569558 102105638565119374 185567599080707618)) (.seq (.w4 49048730679450574 48486347564057966 125472592776070494 185601228616306974) (.seq (.w4 106467989410218089 188944856370975898 4011746445301474 30336623350841346) (.w4 154604930803106558 22592067140258730 74948637681847638 48486347558815082))))) (.seq (.seq (.seq (.w4 78184530428101982 167834658262418810 168676931511717358 185605557963260958) (.w4 77196975740097813 98170894463472766 241865025395690366 118860031097640334)) (.seq (.w4 250445425101049206 159109831830735678 57774291651725654 48486347559077234) (.w4 48626290502731102 170504968279492782 99998690729988770 52852979732941814))) (.seq (.seq (.w4 14572697553406990 211117079724714 122652920823874650 43702028914720946) (.w4 63262851939633618 204565454755269590 110549892203872322 52291619962687790)) (.seq (.w4 54255794307795442 104219316365231458 120260881892447006 261983966445505954) (.seq (.w4 156856636065781970 233273312658395510 105061125859350199 93380927897370803) (.w4 63263672188339762 208681493719485642 0 0))))))))
def a5 : List (Nat × Nat) := [(1490,5192886185096548333527327810109536),(1130,13757579283),(1810,35352758397664869713149845161694719768188552478739),(1533,18818573234784774030999087887500538240528304799763),(1133,18818573234784774030999087887500538240530116771859),(1330,1846855500151691311385351673013997759634034427745347560749406741594131),(508,167635518857273483826391888848430303756006448854990867),(1904,703217647915810947676181364755),(765,22016344075438337692293172648213984905195593924627),(1318,22016344075439667042042836610114064412791833624595),(1453,1304286573525421805890379771186906726000248385681759228632046466498579),(44,17539447068547588639424212435078083393572168794131),(1482,387216508578566605129338198719321073829066254474550779476613827855119612348474423605805863755589688205417697850568217525115027308529237727870995)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166286717837711357 100277124827777218 85220283701466806 168675011719399978) (.w4 157140524769021346 84093533415218126 48907774083008718 159386680928831998)) (.seq (.w4 159109831735054846 49189257639037722 261983532602299142 51442595002881835) (.w4 109704882969314042 6263847021642554 26952154732239558 154604930741371934))) (.seq (.seq (.w4 6301050028104982 123358223183056117 88456984003416954 23576623835581646) (.w4 12174525236450734 6544295356203094 29062886411272374 110692635352568554)) (.seq (.w4 99853439229170962 154604840536445366 101268265859486062 48907774083007950) (.w4 59885276661614262 167834658262680962 104219161844977134 155593288479738758)))) (.seq (.seq (.seq (.w4 30329815875883447 103798766119619646 57211410434134455 57774957413992018) (.w4 352661936834579 157562977671647566 168675011542844254 155593288602423670)) (.seq (.w4 12596595938854375 261983111743344950 53131921691969551 72693955933311874) (.w4 101268265914533390 48907774046963150 172479047032703914 49330875671187966))) (.seq (.seq (.w4 22873009555703158 84801838088789270 159109831632815490 167834658316948634) (.w4 6301054321757678 212868850622208801 168674813060292034 33426504398345574)) (.seq (.w4 156997386428416878 120512950239039858 229161612659333130 54539300826059650) (.seq (.w4 189927454775909562 6269292895076534 100416896068030790 52291972099939278) (.w4 48907774046964054 172197584880470954 78184534687814434 103799126830548346)))))) (.seq (.seq (.seq (.seq (.w4 49612552535874378 125472592776070526 159109831679873310 44691056753547051) (.w4 33707554026882218 37090936135552318 119838660821717690 208646949402512698)) (.seq (.w4 107740210479303558 261987630048416118 49049581082973746 49470741211841902) (.w4 154181747612914414 122339350721923866 172197576233523206 121252993519390114))) (.seq (.seq (.w4 63265006955632178 258049643209228858 80293143556492350 352047926150670) (.w4 157560688577545150 88456232444038022 172481293296929142 120969100524458414)) (.seq (.w4 157275562835643742 199925245249392938 49612552446478542 49189257639036286) (.seq (.w4 185567126580824978 170504959689296214 99998690729988770 241864757867024810) (.w4 236656445549380894 48486347699719510 48626290502731102 170504968279492782))))) (.seq (.seq (.seq (.w4 99998690729988770 1759331533032366 111393801502655238 268036352807996398) (.w4 33706639204745334 154604930741375358 54153496975055822 71322491259391401)) (.seq (.w4 352047782237701 157279290902119358 78849830484644138 91552186618024566) (.w4 258747536756640118 89581831698582298 120514590864246130 265925135774980102))) (.seq (.seq (.w4 105208915445745642 159249413889397534 171349393209624750 185568462446594950) (.w4 84795829280901462 167834658262680962 199920653926600174 216387527263228330)) (.seq (.w4 6266441148335402 172197176918741502 107740210436051718 49049581082973746) (.seq (.w4 49189257639036270 154181747612914414 80296699695434522 19495700620582074) (.w4 85503897638732322 91550150746774958 245799155157501966 120263931269418394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 250446060859890642 94510079077326102 84795829280901894 167834658262680962) (.w4 105063586775109102 71517682696371 30336631940776938 155588499713888630)) (.seq (.w4 27093098389373570 6376075689656706 19499600530703598 155167811964701762) (.w4 71322349468848426 77477514405812005 71285322477148066 27095477879246206))) (.seq (.seq (.w4 72555851271705274 194151069814162050 121952699525175074 199925597384678350) (.w4 60871530009006506 74803467607672998 48767826830230882 49189257639036262)) (.seq (.w4 154181747612914414 234858971496254234 252420044818811985 13588611928785758) (.w4 189787881153692202 154604840536442370 261983532650533230 72692688804152835)))) (.seq (.seq (.seq (.w4 252414306808299594 22873048145140686 89863911227759894 85505392258517598) (.w4 123500665842764010 103514074151065014 105063565244701646 261983532573199238)) (.seq (.w4 107453899375154615 261983966536862690 19499599513752362 198371296110120010) (.w4 1201527998848450 71517653893262 261983532650534798 116853354770402086))) (.seq (.seq (.w4 85500195299726770 115480982648588522 198377386249489862 195561214732993190) (.w4 94512866418427918 48907774092052822 159249413873798058 78182726503831090)) (.seq (.w4 103799126830548346 218747210451059338 241155020029887594 103513348484432778) (.seq (.w4 27099961624562602 37929751722786818 157556646858786038 155590011544867514) (.w4 13721958805183451 59183479059316810 250868251809750202 157556646858784886)))))) (.seq (.seq (.seq (.seq (.w4 120404604379529986 99998785123718582 84098644607177002 103798645793949042) (.w4 119276827616515511 22596207577467850 118715715818425678 172622030724863414)) (.seq (.w4 261990477473585682 49049581082973746 49470741211841902 154181747612914414) (.w4 122483966568237850 175963013859050790 256955246904543450 120967549955150729))) (.seq (.seq (.w4 159249413968168230 267477564662027014 199920890224905134 48907774077899178) (.w4 170504968279492782 99998690729988770 49052729336302583 121251447452534126)) (.seq (.w4 159107478024031542 52567153972054918 97745035427649598 175718122294282226) (.seq (.w4 122374761746205474 162763594692757878 245800516793340458 172619784508608946) (.w4 250586768180579638 199925597523610998 94506939318735274 48486811415545202))))) (.seq (.seq (.seq (.w4 49470741211841886 154181747612914414 226627534697728794 243829874056431590) (.w4 168678889980365542 172052268924209450 120123073591971194 159109831830736266)) (.seq (.w4 74803467607673134 48767826830230882 125472592776070502 173462160684159262) (.w4 243867875947514746 48907774173974965 172479047032705578 49470741211847498))) (.seq (.seq (.w4 199925043387896318 49189257639039402 154181747612914414 187289700587866906) (.w4 241441232300870633 58196723207572402 17241206834305998 63684424403321966)) (.seq (.w4 156857293223562050 172197585013379438 52568665715479330 55805689248814614) (.seq (.w4 241437332470565470 159109831666110902 48907774087595582 100276935819594238) (.w4 43702445535595458 28500331382244598 2603645713449638 811))))))))
def a6 : List (Nat × Nat) := [(516,745941155782733640197909055187720307064894),(377,34230217354359661232817851551451340814),(515,3894683196283759466513466063585299),(1507,85407401741063892867893991133151477779),(1349,9736106315885851218340272868425747),(1318,653382191984774940020248916223679487606803),(1482,386600815710220036911778507378563276341267),(1416,34231758998254778798859243259498659859),(1889,4315542685107162907862770342772302671556378643),(44,326702977488929080448040735718196151320595),(1793,326692342468179307010812781862203074805779),(506,33234472809077298739855731770960117779),(384,179608140169885882490063212925953528882388752979460115),(1782,326692342468179309731559967795568787587091),(1389,72543076313221879458005011),(1825,79758872638231809522407293971048693779),(765,36890255534834963830703190083555819539),(1162,2687520220998527770004471073643235037145202707),(1732,2687520222327877519678406648641588658656509971),(1330,180356429008240144318021238618748635335197461150171155),(202,5849334959004507030598260544193649560187539888984969214324905846965982457280655201038997839341522631866780468893910973466206734993481743)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157563793776902953 37085150717351174 52288695092056762 155588499615450482) (.w4 22591534567854510 52567093901499670 198935547300349554 218355220375339670)) (.seq (.w4 70778939575730 106752367859269650 241437332421412074 115336972489397122) (.w4 187259403842032914 154604840536442894 49049898811068782 48486811420525934))) (.seq (.seq (.w4 155588448128140638 159390460615660074 205273269870859042 49612552591969158) (.w4 162064185123079550 159109831813829038 170504968279492782 99998690729988770)) (.seq (.w4 261983524016034626 44691056753546955 157556646858785962 157277779083985950) (.w4 267932199795888426 39198463564120297 123919712835011222 97742265132188422)))) (.seq (.seq (.seq (.w4 175718122268724190 268034922423976178 6404283717451782 71397420105842) (.w4 168675011694104958 205269382830689490 157274832828827662 261985924946399522)) (.seq (.w4 48907774087595470 163612078395689898 173463900213154602 49330875671189778) (.w4 103797185692763510 49612552590138186 125472592776070526 159109831679873310))) (.seq (.seq (.w4 84937769401489099 9078124253743958 175716812280368322 2604672278265866) (.w4 22875556458466066 120546806344124790 205269301223427374 103798886418682386)) (.seq (.w4 159251969385371922 155592734568420126 155167811964703274 261985925035659562) (.seq (.w4 94506819159135794 48907774056270194 78181184508594538 167834658262418810) (.w4 173462006115798510 46517473454164982 121252993519388946 243867738594417614)))))) (.seq (.seq (.seq (.seq (.w4 9078081341161681 14285411288416650 70937849823450 101404476467642378) (.w4 104359585688519606 93947081877686882 119278803256936822 22589773597445574)) (.seq (.w4 154745573729830186 261987552739529014 103797108233538174 100557165217481183) (.w4 18225927809335554 116320103215989142 102107042814427138 93523245761758134))) (.seq (.seq (.w4 85219416111124862 120404612922938042 103798886418153950 159251969385371922) (.w4 105208713721353762 155027065886413354 261990477611733306 49049898910553650)) (.seq (.w4 49470741211841902 170504968279492782 99998690729988770 220435085210096450) (.w4 71290510797637006 162064365466617442 194151069663037738 125470522556615986)))) (.seq (.seq (.seq (.w4 159109831819989278 48907774076585534 74944187915634766 49330875568162154) (.w4 82580876107515254 107032635909801405 53136246719580946 94506819244203014)) (.seq (.w4 261983523983264518 54151916233493282 177547039603098669 169945711977890178) (.w4 54119356150780642 156997386425667958 22591534668909482 116848952439673158))) (.seq (.seq (.w4 185846969389880754 85500693577141046 124063620040163714 267896023190408638) (.w4 103798886418682386 171496130872285458 82547804858159534 250447095874126466)) (.seq (.w4 159109831830735678 88033895366462078 49612552408597874 49189257639036286) (.seq (.w4 154181747612914414 103376978842028826 163607521484016630 103801553553492267) (.w4 159251969255741714 120123120766356838 261990477473581354 49612552511231538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49189257639036286 154181747612914414 6302995603720986 225816978748804541) (.w4 267477564662026670 250445648478142642 49330875671057970 125472592776070518)) (.seq (.w4 116428376206283038 97744352587219430 104779779708753642 70375375438506) (.w4 19499600353886394 49049898906094658 125472592776070510 102952679018139934))) (.seq (.seq (.w4 120120135801703798 171210876253314326 197525169212068358 1196391073776114) (.w4 27942415130237998 121811545503105406 97745224398736290 71150215829985002)) (.seq (.w4 154323670515257898 49049898814741454 48344806935954798 154181747612914414) (.w4 121248488084540186 261986500349071786 253860469562214790 17099830356935049)))) (.seq (.seq (.seq (.w4 14567045178786162 352086422913706 116460286647140358 6825985087176894) (.w4 244672718586316770 167834160146877506 156856648938098990 155588959244983574)) (.seq (.w4 71040758531296630 226520236834494225 61998061316408718 71150370330449702) (.w4 165301228873517290 185990391387066814 62562669220662078 48907774056270462))) (.seq (.seq (.w4 78181184508594538 167834658262418810 105063586775109102 85784741320002414) (.w4 261983523983264966 171210876284112214 247773340286290934 171070125951226374)) (.seq (.w4 115059809633377326 48486347699718158 125472592776070494 247912807420203294) (.seq (.w4 121250094416331394 102954697670332842 6938235369098230 18092367215920046) (.w4 226804086841869950 171071362904557786 102107545396515894 105202692258729342)))))) (.seq (.seq (.seq (.seq (.w4 250447095874132262 48907774077900338 78181150147807310 167834658262418810) (.w4 171632418767179246 118857664489524618 107739772275589762 17668100876115222)) (.seq (.w4 243969584967784066 121668973887558706 247913889817237798 120123073556054658) (.w4 107737689264033142 154604840536443818 107774587412613950 229192685612635993))) (.seq (.seq (.w4 208507633484106330 99999107384283646 261985925035658022 57774291688560178) (.w4 49330875568424306 154181747637421430 74803459017476178 71147655869171042)) (.seq (.w4 162345651444418083 71286155700799010 185989738469723334 121389809611376654) (.w4 121952733884913442 94510079135124286 170504959689295554 99998690729988770)))) (.seq (.seq (.seq (.w4 238201949832580086 17527844229582242 13440539681292782 107594632450474058) (.w4 241440523655908058 18085362210512058 4153037955602226 351863065608878)) (.seq (.w4 168678688041141190 157281412584377574 154604866304151842 94506819244200306) (.w4 159249413889266474 49330875616007730 155588461074777462 48907774083006966))) (.seq (.seq (.w4 261983515393331626 24137009703059559 62839299404532914 216103442104519490) (.w4 85359938976552130 123500687349060282 157274824056963174 103797078329332010)) (.seq (.w4 49049748454969670 119802897706059118 245798133045992050 89584266984888614) (.seq (.w4 49612552408597874 125472592776070526 226555459770585374 120967567282608969) (.w4 48907774083009878 3625500052359530 0 0))))))))
def a7 : List (Nat × Nat) := [(1732,552179290720453074761409626131),(504,27520309900197530329719114597690446218797319624007840805683219),(765,475425196113515211027011338259),(392,35352925692731598104060051229463785986722923544595),(125,10060671921542083162804678182928403),(1609,328066433227359346924373896817453291536403),(25,64306313235964522408171658087133347859)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125472592620622573 201149165920391454 102108296946188670 243129871719537250) (.w4 96483328707988862 237776667396217746 121952733884910990 226522225379971858)) (.seq (.w4 89581977825120566 48486347559077234 49470741211841886 170504968279492782) (.w4 99998690729988770 199920890009553810 81982130872357290 47784086055356662))) (.seq (.seq (.w4 241862521490442218 194151069709173370 121248973538400034 154181747549736330) (.w4 159109831830739918 74803467607673174 48767826830230882 49189257639036262)) (.seq (.w4 80294140015905710 18087883270589026 352412843185970 123643031185195966) (.w4 155027143271188854 94510018905575738 181805315048802802 116038649715426137)))) (.seq (.seq (.seq (.w4 125331880979666114 89580092259765686 119808335083146130 155590840438823538) (.w4 159251969385366006 199925597511684870 48907774083010986 78181184508594538)) (.seq (.w4 167834658262418810 105204324263464430 254953354055031395 121249072323697554) (.w4 171634592037014922 226520198217272174 159109831683801190 48907774083008854))) (.seq (.seq (.w4 84795812100507726 49330875568948610 125472592776070518 226555459770585374) (.w4 50033858803467865 227649250632864582 99999107384283646 261985925035658022)) (.seq (.w4 57774291688560178 49330875568424306 154181747637421430 74803459017476178) (.seq (.w4 71147655869171042 106473091822293831 220468314244585822 253546327004746566) (.w4 250445193149225494 168675372340676158 27099961602671642 241865102645333378)))))) (.seq (.seq (.seq (.seq (.w4 48344806935958926 49189257639040562 159110089397701402 48626290502736454) (.w4 121951204909452782 171071457291438671 48344806935957930 106467989401142819)) (.seq (.w4 55246192338470286 71291352611228238 36944005182852294 22309106133177018) (.w4 208365556033064322 250446082230390066 56229482302475070 170504959689295554))) (.seq (.seq (.w4 99998690729988770 8200135382338550 17381584481356590 96340241879601882) (.w4 29907723670199542 636692402209114 38351560429862918 23292889729008690)) (.seq (.w4 267334593780843162 13587857246063818 168674560613745690 122797090098974118) (.w4 154323361264769510 101265418348728618 84093533511032086 80296699602897798)))) (.seq (.seq (.seq (.w4 19495726391303354 24137194460086818 85502832423141386 124767329079591298) (.w4 250447078696357306 48907774092053118 159109831735054846 49189257639037722)) (.seq (.w4 261983515422429958 8797907747900167 85498735003769642 13581994649261014) (.w4 268042382842856474 159106820970978018 37929128988969458 17806373922210478))) (.seq (.seq (.w4 18085362124524374 155027138793510706 157556646858785298 154604930680951482) (.w4 155171076014149958 58055818168802435 8797323702343091 23296828189770630)) (.seq (.w4 13586783537796054 101261445599921178 37929128951880982 5560159435031214) (.seq (.w4 71418895335442 157279290902119350 23264801826476330 123782402739864050) (.w4 218360176987409430 165861984119491250 256777211878905910 208925353461875242))))))) (.seq (.seq (.seq (.seq (.seq (.w4 352412826535082 157279290902119358 157138123914809654 90004044105319998) (.w4 103798761757541730 22307147599780834 219206281084345622 159109831735054846)) (.seq (.w4 49189257639037722 48907774077899526 123362479580945539 80298023547114930) (.w4 110690504919156238 19211262013541622 243975254359608150 170227191249572914))) (.seq (.seq (.w4 123221462933111170 99292808647220354 156997386425667958 56232269585781106) (.w4 48344806951160150 8378628877388678 159109831735054846 49189257639037722)) (.seq (.w4 72551667793990406 184685800511439482 31736657996480762 111401618446163154) (.w4 23292769580548650 24137529407243298 71367335543862 157556646889586698)))) (.seq (.seq (.seq (.w4 168675007235425026 22309922118766038 101268265909948790 8378628740160790) (.w4 159109831735054846 49189257639037722 99326974953591558 28358753246969993)) (.seq (.w4 8240605582786810 11756916868317822 156430815700653658 28640338760631330) (.w4 32721841887576350 33565901710753798 253546507370693574 27097114137792894))) (.seq (.seq (.w4 119844660780532098 99293959605521722 162062385387344198 171352751988611914) (.w4 154745595204667370 156856648937443618 199925597384675694 48907774077899178)) (.seq (.w4 78181184508594538 167834658262418810 107737599053860334 101402499666516262) (.seq (.w4 99576555556508910 250445725868956838 8412748011867482 93382263523448893) (.w4 114914768659612266 17803844188703574 199925597434876214 48907774087598506)))))) (.seq (.seq (.seq (.seq (.w4 118713546794142206 96373686750481186 101546871867638377 93380184868062086) (.w4 120831038735453190 9646756501848922 96339872493404806 54538227219632758)) (.seq (.w4 42016516160817954 32722623542526582 33710307100918290 162062385526282326) (.w4 237782933720335106 171496130878443846 120687625535689138 120263875436809518))) (.seq (.seq (.w4 157276318749887838 261990477614092586 94506819159135794 95914361472092502) (.w4 48486811415545202 49470741211841886 170504968279492782 99998690729988770)) (.seq (.w4 243935428377512950 171072690087856982 154323455760599422 94511324577861930) (.w4 48486347559077234 125472592776070494 121952175521599774 13586023199740230)))) (.seq (.seq (.seq (.w4 101582507160050966 71004513220369077 184863731252793950 115055995722601754) (.w4 121674815051204622 121952699525172622 71288775724045074 159109831830735678)) (.seq (.w4 48907774056270462 78181184508594538 167834658262418810 107737599053860334) (.w4 241865101524965670 100001207658026382 74808076205493742 48767826830230882))) (.seq (.seq (.w4 49189257639036262 353000376733046 103937781447984170 182049131813865986) (.w4 171072689984576162 154323455760599474 84093533509062954 74803467607673510)) (.seq (.w4 155589006421067106 171636623492451702 78181184508594538 167834658262418810) (.seq (.w4 122095872292883950 95528621909021458 190071619537672793 171634609278356122) (.w4 121812004952153118 22308345795379586 2715 0))))))))
def a8 : List (Nat × Nat) := [(25,4908939869217056449991546071678995),(1609,596745134237813241435904016403),(1388,8356897507147965741388139964080156),(34,84626873552489231146975240),(59,299349153030060051079573928530338440690642431206752275),(684,1304317430653083467181050309027971590625568793242019993440926600265747),(506,475425196113519714626638708755),(1799,7849923942505391066035731636486163),(678,517467072512192823481502541754815015378442795536734732929245667324476130001703840748409315347)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118856534889139585 199925597523611018 48907774087598506 78181184508594538) (.w4 167834658262418810 105204324263464430 225815733242989211 99997793009601994)) (.seq (.w4 84095504939031502 49330875568424306 242110908977317238 9078162959571662) (.w4 42016516169597442 157556646858785298 122515744002085562 154604866304151926))) (.seq (.seq (.w4 89582295556886898 261983515422429954 17803569409854279 42018320233863886) (.w4 33706639215886526 123079681810174334 22309990767857046 154604866304151926)) (.seq (.w4 94510079135125874 101580449918290862 101545742172753213 49049581155850326) (.w4 162064477188982126 99998841123180974 171349393209624750 6685625777425223)))) (.seq (.seq (.seq (.w4 33714524758809802 155586755959918022 122797115870745274 245801191045533110) (.w4 154604930673218306 84799192380808142 167834658262680962 95528621939035630)) (.seq (.w4 85501574049892969 102108413015687734 17803844269965570 94513218656735542) (.w4 118715762997658994 95211661908410875 208925344872071814 352412824700074))) (.seq (.seq (.w4 157557067796647274 103800587230711138 237782933836860766 171212388230828358) (.w4 120687625535689138 120263875436809518 71286748428963158 154604930684623142)) (.seq (.w4 199925597523612018 49049941790364074 49470741211841902 170504968279492782) (.seq (.w4 99998690729988770 100276055308274679 243089422932443770 80855858280073958) (.w4 122233637538434118 159108470196474546 102107992228268283 78565872045478)))))) (.seq (.seq (.seq (.seq (.w4 155167811964700922 168537886192374058 22310639420116370 261987690178612534) (.w4 197665804577573115 122344259792477650 122936710871719226 23435908036369874)) (.seq (.w4 80857425841822082 102534903228730570 22310639420116370 155307488693652790) (.w4 206781023446698998 122655218696390282 195556159599349142 206853779082779598))) (.seq (.seq (.w4 103237749009352961 87194122030879238 48907774075538322 84801593307761494) (.w4 49330875568948610 125472592776070518 159107478130856222 254984196261876498)) (.seq (.w4 83389395121411437 122656455648806538 254949698969077074 196405476568795430) (.w4 196258429663641782 80856897774619478 120263931269415546 155449699269283218)))) (.seq (.seq (.seq (.w4 168395533858574654 155167811964701686 199925597523611946 48907774077899178) (.w4 154181747612914414 104780396989483802 499936427705594 177968835420949366)) (.seq (.w4 228213965617299458 206537308693399014 99999107371438846 94511324664893738) (.w4 48907774053385754 105062036194265262 125473395921063306 48626290502734110))) (.seq (.seq (.w4 37085803548051534 121386906220961046 206362624912592246 6545631315299234) (.w4 32580730701939946 55768598879470490 188943447569532874 205833539705570554)) (.seq (.w4 49049898814741454 37088049791829358 121386906220961046 255761483325312374) (.seq (.w4 159107430802850386 55768599025615206 44827950256031690 171069928383123974) (.w4 254811504210807174 49048730764515862 194154746320979310 199919077575166030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99995486613473454 48767827005607306 154181747650659686 226630317884378486) (.w4 58478958533086038 101403716363032302 165161350395398630 250447581213954642)) (.seq (.w4 50878279469173566 49049701247683058 250727016026146158 48486347694349018) (.w4 49330875709064542 48767827005605238 167834658410661222 121248397935971822))) (.seq (.seq (.w4 226625073672556970 99999107290171782 205866756975037934 54397180344993329) (.w4 205832087897180962 254807754702000646 208367776642702294 56230727832246854)) (.seq (.w4 48486347559077234 48626290502731102 170504968279492782 99998690729988770) (.w4 159107430813600758 168820134357539915 12174550835594654 13440432384573526)))) (.seq (.seq (.seq (.w4 157281743419932854 156997386425798946 261983524148939558 102954328305373510) (.w4 106469840693271655 121253006532610830 253649536191369642 352000721230514)) (.seq (.w4 176836853840674822 244675205382996554 197244957984229318 48490165895761286) (.w4 48907774057842014 105062044784462346 159107430944014978 165301220377432846))) (.seq (.seq (.w4 221979572632097374 115052903184663210 243131336265760954 22591736324623066) (.w4 171071659216411926 91832686518274126 78184530428105214 167834658262418810)) (.seq (.w4 171632418767179246 70160088448009467 171071362836268282 49049898910553650) (.seq (.w4 48344806935954798 170504968279492782 99998690729988770 254810460493515766) (.w4 6545609638315259 12599121431041810 85219347477501674 162345651534632350)))))) (.seq (.seq (.seq (.seq (.w4 94511324473397694 167834658262156658 107737599053860334 121249068051268226) (.w4 237460696485663146 182046022250203354 98166895722568446 254810460421688702)) (.seq (.w4 159109831819988362 78181167328201046 167834658262418810 107737599053860334) (.w4 23856359352736843 8096148666127830 113652417429045710 64534153573238582))) (.seq (.seq (.w4 67626564435252330 115195483265375018 250447095832714634 68611434834368050) (.w4 48486845775283570 49612724222100830 125472592776070526 107737659132940574)) (.seq (.w4 103801892764715946 115194018823839115 108584334559085042 122659384925423602) (.seq (.w4 80293586904615418 154745595305986850 49049898814735822 48344806950110574) (.w4 172197585024123522 172338288068202930 162060886522008358 49189257639039406))))) (.seq (.seq (.seq (.w4 85219837229863686 49470741211847498 154181747612914414 122372171876600602) (.w4 266107182363382186 102107184792145097 168675011545996682 107742542634880406)) (.seq (.w4 254812723924372394 170504976869689706 99998690729988770 23264990808315442) (.w4 109564145438229166 188522673927160766 110696621080906518 22596009919320438))) (.seq (.seq (.w4 215860871010786582 29062929149924949 97745336108357207 215821864061967046) (.w4 12601977547197514 94506819155331898 261983523961242994 162062037583860482)) (.seq (.w4 49189257639039406 245800624115618566 49470741211847754 154181747612914414) (.seq (.w4 215860978411703066 109705797765503685 30336287152639182 234258904435556847) (.w4 17384457913572318 84937769371896590 93804385795772950 65128473967265594))))))))
def a9 : List (Nat × Nat) := [(1686,35352903391987064329436431806097912079436380110867),(138,1277592808972937977446858465299),(1908,460552082178227185908015554579),(1469,9736069174963150577151420383100947),(765,7084387482903922343955),(1810,328065436306303076839677160496467519209491),(1890,23112682185016230853311329545108992641925560664083),(1429,212357466574182553822706376835993035841562),(1533,12706331381812667989851532367653662498731167641000905565011987),(452,280421251909135518792111671261319137591315),(123,2596462898077505603367646919917587),(462,5769961751626243911504454819584950664484713288249864930040379316408659662347519589110184551369710144702760806747203103393142269150494739)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67772567504357249 155169667303409338 85078695845234418 101966288191423858) (.w4 103799122733761154 159249413779819074 171349393209624750 245800624115620814)) (.seq (.w4 49470741211847754 154181747612914414 215860978411703066 42011504136881373) (.w4 30333736987852810 154604930741371934 5525934011912562 40469971482510254))) (.seq (.seq (.w4 169945711978283506 65096880242625554 104359590155457970 100277910818982498) (.w4 154745595204671478 56229417777959202 90003116350048894 22591478629860706)) (.seq (.w4 103799122638216470 159249413779819074 171349393209624750 245800624115620814) (.w4 49470741211847754 154181747612914414 155590149023533850 204005004578822135)))) (.seq (.seq (.seq (.w4 20903041228932794 110838200453369082 101972305539043622 72131567560133510) (.w4 166707336738702426 80298852611853018 43842882434308870 42011504136881378)) (.seq (.w4 352219536752926 168675011664479166 154604930785283498 79307668543050098) (.w4 105063646806607218 103799122733761154 159249413779819074 171349393209624750))) (.seq (.seq (.w4 245800624115620814 49470741211847754 154181747612914414 155590149023533850) (.w4 12602143990848906 155024329905081418 63723646183211650 157555813676155829)) (.seq (.w4 123078316010576674 102107188908197650 157282263017658358 171210442476687658) (.seq (.w4 84802113001294726 167834658262680962 199920653926600174 225819902752428458) (.w4 84098292434406270 172338309429134706 159109831735054846 170504968279492782)))))) (.seq (.seq (.seq (.seq (.w4 99998690729988770 114322145863340806 60590093818205862 117309878530283098) (.w4 244398072420827730 42011504029931806 258746248157135134 65092117124546570)) (.seq (.w4 168675011662647678 103802017412746658 22596143078775626 157138123914154358) (.w4 159109831830739918 84795829280900850 167834658262680962 101967362031291886))) (.seq (.seq (.w4 57323119342586870 110269598196237790 117593247578522402 2604990036509498) (.w4 17384200127056658 65092709742740222 105068178045078882 44685151376704542)) (.seq (.w4 226236545471284322 157556646858785962 154604930696417978 157138261321257286) (.w4 103519314161861863 162062385430463718 159249693062273866 120123137995248414)))) (.seq (.seq (.seq (.w4 159109831819992138 48907774053386582 78181184508594538 167834658262418810) (.w4 101967362031291886 162623869912714230 103234196905596654 228071389952278602)) (.seq (.w4 184020341306492874 30336627502287938 157280068257515322 125472188983480994) (.w4 56230727832244510 48907774053385754 74944187915634766 49330875568162154))) (.seq (.seq (.w4 155585982814029174 27803649066074498 252311987822464386 37794159574319385) (.w4 157279935169893386 156997386425798946 40885396796444998 35259892879131338)) (.seq (.w4 250060123615072634 71646707652225 250025939996050478 13582016117279598) (.seq (.w4 157277843464720710 157138196928729378 22591573169082794 226236849574747414) (.w4 264375374061962474 122513115365442314 159111725813668326 234261149795191722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67624365410944806 102106196799586886 243973987477291290 189784917545779990) (.w4 184019014171561390 162062385465591314 171352751987563338 154604840536448002)) (.seq (.w4 159109831819989358 84795829280901022 49330875568948610 125472592776070518) (.w4 107737659132940574 252315127351680074 43845871731544937 44685293077332990))) (.seq (.seq (.w4 12315687734150314 27096774755680266 36806609250489018 155590518433448322) (.w4 157277877824327102 199922397683716390 49470741211845034 154181747612914414)) (.seq (.w4 261983524013542170 201330159133168751 37372707351758046 37929060241048822) (.w4 157556646858785118 157138123914154358 168675003072711594 64394733690913538)))) (.seq (.seq (.seq (.w4 97890307497494530 240312854122270086 23295161744821486 38069505655117150) (.w4 27098041772475430 208367776530504410 74808076295150150 48767826830230882)) (.seq (.w4 49189257639036262 154181747612914414 252277563567704858 159107430800362322) (.w4 254808935700824450 71516627639574 157279935198073906 155590084556820770))) (.seq (.seq (.w4 102105784570518923 194853902339083462 165298982613746378 190071619620639318) (.w4 81846969210966394 57353668433220370 154322356209254786 199925245196570990)) (.seq (.w4 48907774087598506 78181184508594538 167834658262418810 22591418598886894) (.seq (.w4 254812921567583510 23258621323971410 37084742662299054 233276125819112862) (.w4 20942696495518122 117340291098282977 215859449233477073 23298640840564105)))))) (.seq (.seq (.seq (.seq (.w4 212161765865360646 175995216357560646 103796330815882898 245802969277732770) (.w4 171353147113411362 100423896841782878 84095504939031502 49612552408597874)) (.seq (.w4 49189257639036286 154181747612914414 254808510559750938 199045692953133698) (.w4 245798437991943046 121952781134926594 199925597311409154 49470741211845034))) (.seq (.seq (.w4 154181747612914414 254808510559750938 13721958805183491 355088572547146) (.w4 212866479884797586 44126011056265490 103795566413939458 245802771649858910)) (.seq (.w4 172197176917693218 120263875436417798 157281919510318422 199925597523611946) (.seq (.w4 49048777854226858 49470741211841902 170504968279492782 99998690729988770) (.w4 95322241201015634 102955741396931406 74944205096028838 167834658261894506))))) (.seq (.seq (.seq (.w4 252310183966871022 121388598491027605 72275449896705026 49049941825751734) (.w4 125472592776070510 242106609710207262 222300225216650206 13440814637714662)) (.seq (.w4 52291972238871362 6690285750127506 168678688041140234 157277310934912442) (.w4 89579950501466410 201330312721437098 188946217930789594 261987548444433122))) (.seq (.seq (.w4 352150822519714 103799045327094718 26955977250378102 109283194547902039) (.w4 80293591294479066 14147701917289250 221169678084148054 104218994250030030)) (.seq (.w4 352580387150818 123643031185195966 157277310934915698 89579950501466410) (.seq (.w4 225819902710616490 199925245196176842 48907774077899178 44157888108497070) (.w4 117448550091261833 212908025227320098 0 0))))))))
def a10 : List (Nat × Nat) := [(462,174245675873234843200590294664373384634387),(70,95791294386116982085877429876770920244472925529669651),(1776,21270224078385108324605762623517360147),(1414,21923951980540297454882488792231278130409404489747),(1707,4056944965922366842856785928904723),(1890,20279762638541203841407512767521406559997856563219),(833,8855085709464342749203),(1533,74962255937871109790572563),(1810,475417941304218926239713591315),(1792,42540468498600943662472855070377107475),(685,5132046377275998963236741325586451),(1429,204054367291335235795421940312616794777740285029016069920342147091),(1571,225446830684419219695362442566348444230119176449330603844832591891),(313,4315539964842191221061511831125733829104631827),(1512,112185789693373798812242352675076174154554473097935081145708916799266563031059)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101967044124022689 157556646858784958 103799122604921530 212905383739855222) (.w4 93381288562333757 70160088287218274 102246470447863714 85218217835042958)) (.seq (.w4 162066882226756210 159249332285021002 250445304887972638 68614381219945750) (.w4 48907774083009150 84795812100508158 49330875568948610 125472592776070518))) (.seq (.seq (.w4 107737659132940574 229162566126476362 52853637929436802 33988122770349270) (.w4 157558807311092430 168680135604112014 103801562112132626 72275647530995126)) (.seq (.w4 171212388230828358 122797283417985454 154604930790264202 261985925035658022) (.w4 57774291748722226 84795829280901798 78181184508594698 167834658262418810)))) (.seq (.seq (.seq (.w4 107737599053860334 159109831590091850 173883839612427338 54397180342471099) (.w4 162342481907485762 252138943696015886 236793978887674182 27098325443348922)) (.seq (.w4 101263764831536154 95915284868568626 49330875568424306 125472592776070518) (.w4 159107430793154846 72276695465394562 259035088157645774 641129100805642))) (.seq (.seq (.w4 194711485544074438 181906921077542270 162345651516019430 205553340403489918) (.w4 157279157692732158 199922393388749090 49049941765851774 48344806935954798)) (.seq (.w4 49470741217085802 170504968279492782 99998690729988770 13586023199740230) (.seq (.w4 91411204396486018 121388598569800462 205586012232424446 241018379890793141) (.w4 212048983950178 223421911703027714 121534137697506354 184863731252796258)))))) (.seq (.seq (.seq (.seq (.w4 171772619432465690 91416693233750798 121249059331047810 100420993418727714) (.w4 159109831830739918 84795829280901758 49330875568948610 125472592776070518)) (.seq (.w4 90255610008637726 64393639583091610 67767173073408634 23433502723342738) (.w4 49049941775947314 49470741217084782 159107482306939730 20484499712875470))) (.seq (.seq (.w4 60589453791792370 20515600694708106 20480420619426349 14426024221543702) (.w4 267336620864765958 13583373304010962 122515735424336922 154604836241480166)) (.seq (.w4 49049108732383594 54679681924138350 159109831735054846 49189257639037722) (.w4 125151244471177990 23295672916443606 102247986547987874 60590080812847638)))) (.seq (.seq (.seq (.w4 103935732622755782 36944417509280182 261985924918608258 88033895362004894) (.w4 250444029357001554 33706639220999222 157277310932554110 242109611944120618)) (.seq (.w4 115618885419867102 101401744868841646 89581007162514382 218077825658424619) (.w4 101966730591406026 118291823973406775 244391333685300054 118578723617970946))) (.seq (.seq (.w4 89581505378717118 33706639204748114 157277310932554110 67733535999594794) (.w4 6125428735674042 37370577160438782 118571748438115074 72275647584213046)) (.seq (.w4 353001220806050 157279290902119358 261987552739397934 48907774077896606) (.seq (.w4 103799131239156562 159249413779823586 78182726503831090 250447589696800122) (.w4 30470642441752902 71255863001966 123076082573574934 227649576995723318))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123643675296204806 14148865847528878 162062385613440530 171352751987563338) (.w4 154604840536447998 250445425133818222 84095504939031830 49612552408597874)) (.seq (.w4 49189257639036286 154181747612914414 221176739089025818 69883621282847743) (.w4 116039908195502934 37928957157508094 27096774755680266 251147716721968154))) (.seq (.seq (.w4 72273646040320902 171214655889539458 124626870766604718 157281837784567202) (.w4 199925597523611946 48907774063481258 78181184508594538 167834658262418810)) (.seq (.w4 101967362031291886 252173144539073526 353001220800749 218076416992805822) (.w4 219203785666134786 162062892282349074 155587498927659334 171352751987563338)))) (.seq (.seq (.seq (.w4 120263875436809574 254811972443245910 261990477611733366 84092245020841522) (.w4 49612552408597874 49189257639036286 154181747612914414 110521889943391002)) (.seq (.w4 102107188843053122 171073579146085302 94510237884287534 48486347559077234) (.w4 125472592776070494 159107478037795102 57211990236501739 175430840501864018))) (.seq (.seq (.w4 115197102452053746 13440814549634006 250445425131719490 62562669278464830) (.w4 48907774056269418 59885276661614262 48767165406315906 125472592776070502)) (.seq (.w4 165019942902370590 634573949473374 191755332573534230 240593719294365086) (.seq (.w4 48907774087600894 154181747612914414 168396135091735322 97782225640033698) (.w4 262545876961525837 2325683988666862 154321638931498950 190073621011697958)))))) (.seq (.seq (.seq (.seq (.w4 99999794505257634 206399010767967794 102530930560402050 159108470195948534) (.w4 226763784082231986 99999107316386010 16504467466685934 98168132692936650)) (.seq (.w4 167835255370877490 261983524107916578 168396135096585562 199920731206781722) (.w4 97782225732702526 64393386179366129 154748210756520822 94507317413351734))) (.seq (.seq (.w4 167834658262156658 101967362031291886 2715182906150306 233561874189978386) (.w4 70016971431018498 154326140144782166 122372914813276454 190071018253519590)) (.seq (.w4 22594665627849378 168396135108254998 199920731206781722 155306801364666370) (.seq (.w4 250445648473955402 70160088448010971 190071787052665562 49049898948564714) (.w4 125472592776070510 102530548157452574 22592114396827026 254809962275740950))))) (.seq (.seq (.seq (.w4 191758561476710826 91838553494587658 234546186298791202 73484774087422) (.w4 229760974194152798 206395265454773746 49049898948566294 125472592776070510)) (.seq (.w4 102530548157452574 122797128796409234 206431566743015742 122342821038856341) (.w4 103796562928278834 48907774088910386 78181184508594538 167834658262418810))) (.seq (.seq (.w4 171632418767179246 250446112258986770 168397260422319506 246369007216268787) (.w4 190071787120955994 82408557677188594 171776403221710854 122234178800521998)) (.seq (.w4 250450136723427646 49049941860226610 125472592776070510 254843694930006302) (.seq (.w4 159111171789362613 64533505087937299 155165934980499674 48907774087595934) (.w4 172853042 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1512,225446880956402940615668549256878302505182953299913787454246879251),(622,149311194236051051288838254),(145,330771803228964323022743704025703239139913726903722003),(1549,745941322565131426881264498857562097295514),(363,311735538375384490445690364909808964075539),(697,42041906568334702900821352670152638483),(1573,10344660323755837881335049495208062),(1810,7084279377821167779859),(1732,9736032017720431103574895059271699),(1318,125753656672315271828285208319549564594943690404286877357727183479031242113043)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170504976869692569 99998690729988770 15977056249416530 69742883712863286) (.w4 199923265218217930 54684290362315178 6685767384112078 84097540768830619)) (.seq (.w4 49330875568424306 72135394350826870 33706639204750490 216387644452311422) (.w4 198233698158316354 172197541990962062 91697794594575110 157279157708065142))) (.seq (.seq (.w4 159109831819989290 49049748526532510 48344806935954798 170504968279492782) (.w4 99998690729988770 254808433255713618 165158437474373958 76496380612249490)) (.seq (.w4 171636786782341398 239894550247705982 250443780057924226 84799192380808470) (.w4 49330875568948610 243830909163996534 48907774077901898 154181747612914414)))) (.seq (.seq (.seq (.w4 102105474120256282 64530915170257742 68614260918785130 48486845775283570) (.w4 49612724222100830 125472592776070526 183911824705261854 102107189070597181)) (.seq (.w4 175852894119299611 72130395941178722 90988854335571842 166423108625170622) (.w4 54681661908390270 120404088905730606 159249693130691070 157275549950743302))) (.seq (.seq (.w4 199925245247033658 89582295472607658 49470741193230698 101965811450448046) (.w4 243832446759930870 48907774077901898 154181747612914414 256921229616712474)) (.seq (.w4 123783850279508242 199925245196176770 48907774077899178 256952970501753006) (.seq (.w4 225818245795223729 120123125110346158 46099690260989222 84095504939031502) (.w4 49330875568424306 125472592776070518 254808433248506142 1759422621058335)))))) (.seq (.seq (.seq (.seq (.w4 33709778919686154 157559017887565458 168681776301541690 46517508831907270) (.w4 159249693062273866 46095249138193182 154745668299723078 199925245247033654)) (.seq (.w4 48907774077899178 78181184508594538 167834658262418810 105204324263464430) (.w4 70159705125264458 239188972901832610 117445436193309774 125190804271727542))) (.seq (.seq (.w4 176134424975184506 54677860843195834 251146587210320246 172481293290769286) (.w4 159249693061485346 3591750312727326 250447078696356754 94507317375342130)) (.seq (.w4 84795829280901618 49330875568948610 125472592776070518 107737659132940574) (.w4 47823002936871854 184863731252796257 82409631386244378 253260819159520018)))) (.seq (.seq (.seq (.w4 122091225039308806 159109831819988354 48907774088907390 78181184508594538) (.w4 167834658262418810 47959350874934766 177823558193453425 195134655821055830)) (.seq (.w4 95211812277782406 54683757765003270 172340555802418146 171353147113411330) (.w4 250445425131980114 159109831830735678 95914361445615518 64812201150973298))) (.seq (.seq (.w4 49330875568948610 125472592776070518 105204384342544670 93100621060932947) (.w4 47501030536316750 120543726984825026 54683203792605814 227647833158257294)) (.seq (.w4 172481293207144998 120687625535689506 47781839844871538 199925245249392954) (.seq (.w4 79308140995088810 91129016256891558 64812201150448994 49330875568948610) (.w4 125472592776070518 107737659132940574 47823002936871854 65798592075205141))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67485079573038890 86910477974308742 251148953603999250 245800229090300414) (.w4 159249332285018918 121952725301007110 250447095956833614 95914692258895410)) (.seq (.w4 91130270387209586 64812201150448994 49330875568948610 125472592776070518) (.w4 107737659132940574 122343504094759854 46516083016140434 49049581116921590))) (.seq (.seq (.w4 167835427174548846 50599832317266714 70020416105024470 102534679888203098) (.w4 122796746624797614 159108470195952590 194395798132822706 173043324147538490)) (.seq (.w4 95071912249985458 122936401620834454 70020415899240394 122800878241122194) (.w4 168960519582584154 168395533845467830 107742323472276242 261990477611733366)))) (.seq (.seq (.seq (.w4 95915018676409906 167834658262156658 107772783425949166 19070988382307301) (.w4 103794668641648906 41595781333189662 255126617361947730 179229601682751565)) (.seq (.w4 24136575899081326 154604844828655966 103801892976921382 154181747650661230) (.w4 164316238338920974 159105205952120910 186830370876063835 60590999884470894))) (.seq (.seq (.w4 22593085049080630 121253130957033798 125473829663743254 171071375787102494) (.w4 48344806935958078 99712593399615914 12174525201585462 70375189446934)) (.seq (.w4 245094982369345722 154604844828658754 255087387219528486 19113109274037622) (.seq (.w4 216666215875805917 3026227538631862 23995743912264402 12597107048776358) (.w4 100419314005380294 118853498352638926 28922136069086290 180602454748237174)))))) (.seq (.seq (.seq (.seq (.w4 106468543461004778 64390439666126062 68053303738043298 68611241445361542) (.w4 162345655673621418 19071589770397698 121253130957036494 83494592901222826)) (.seq (.w4 121529318789547646 251294050413381518 170086453738274826 102954422832929466) (.w4 164314185387283198 48907774077901774 170504942508902478 99998690729988770))) (.seq (.seq (.w4 159107430937592450 32967854601735158 43840704769622958 30329751253746842) (.w4 37087534471126170 245097704340823318 108410316564794742 248050534264930770)) (.seq (.w4 65521296064975454 167834658261632354 24139530970795502 237955196240468590) (.seq (.w4 171071380081804849 238060521771702890 56229482291724478 48486347559077234) (.w4 125472592776070494 68085047882486046 207095431033717969 35398680322316910))))) (.seq (.seq (.seq (.w4 207131663503002998 232433921286013605 55774324217021014 24737673894105606) (.w4 171072720190511473 58483519657280190 99999107248494334 62563914669300686)) (.seq (.w4 57774291651724862 49330875568424306 255090324888814966 74947417802741134) (.w4 48486347558815082 44969336390878558 22593222454480250 15974423445478678))) (.seq (.seq (.w4 352580371153486 157280167075447742 125472592776073514 54821999893877022) (.w4 255090324811091218 44969336390884302 22593222454480250 34095330617924886)) (.seq (.w4 207095431157448726 155590011544869486 227050778002787702 195280358253855946) (.seq (.w4 102111071558503622 155588997943199254 159107430937595186 23399281646570486) (.w4 237923989021203338 251286796218335422 63411482 0))))))))
def a12 : List (Nat × Nat) := [(1537,4315538601885035057959585965765855737208258656),(1825,7849926414453435042632304706191379),(765,864780197218746387),(1812,314474551751472429248616456211),(135,18270510099007447759678258332222774072009784819731),(249,1226140121415082775315359212514535820061310057659085619219),(22,328071251841118199354097974583722489675795),(319,2596462903819903187989239825694739),(1691,703210394361023868139020222483),(1690,47866732330170100622237283067540639522138750189587),(1471,4056868196410598064142869378367507),(1651,261358128019388834098719730620483605102611),(175,15201076486822132162714),(1402,4056868196410598041624871241515027),(389,2687520222327877532057807041495362819875667987),(483,815634659094016758263262671939105802166969404450917887220478485200915)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72131555585623573 199925245196178082 121253130957030018 3174588669956522) (.w4 225818310341068687 48771640809689854 48344806935954790 210087386879428782)) (.seq (.w4 232428694350928181 102107180360209838 54396824003871422 168675252219743614) (.w4 56232269585386874 155585982764615026 159107430937595186 170363310599544086))) (.seq (.seq (.w4 207136718715163362 237924053486341393 102105681404300526 159104467194413718) (.w4 167834658261632354 107737599053860334 64394729432126042 23292687925316846)) (.seq (.w4 67730499460989594 202738053642521398 157274725227364354 48344807010275618) (.w4 105062027604068254 255090324888814210 102957467961724278 44403404517115414)))) (.seq (.seq (.seq (.w4 102106119589664654 168820134314312222 25122670550128090 207102784216301578) (.w4 184863735470294546 102954710604518682 118852905616213526 157277843496311890)) (.seq (.w4 100420989121532194 84799192380808142 49330875568948610 125472592776070518) (.w4 22591654771626270 44403696560086294 155592773209096374 119137915390202554))) (.seq (.seq (.w4 68086615596405110 108582715345411081 83533070250347250 122376505472785358) (.w4 193443859442012586 81698582524398454 21181062978404354 223564874059029926)) (.seq (.w4 155027065883529590 159111373626085674 109818133925790338 85359135898797722) (.seq (.w4 13021565614754858 167830170157646494 54860431189152170 16290761576743573) (.w4 59464193784224553 20759421732326446 109568990301455894 54860431189148110)))))) (.seq (.seq (.seq (.seq (.w4 109705359716453425 54820367895036574 24136683492150326 155590101624094730) (.w4 84095367460363274 257340574318396034 194964314296224646 216105928810367810)) (.seq (.w4 166427145950527502 20479372596153142 175394720937740190 101404875997775562) (.w4 23438751177575582 101268265943898114 48907774048276906 59885276661614262))) (.seq (.seq (.w4 167834658262680962 22591418598886894 21186255640665366 166705613521390582) (.w4 235808812158093506 23995748220475750 122373739372550146 223564874197959258)) (.seq (.w4 157138192633762166 92395829773928350 159249413964105730 171349393209624750) (.w4 257340574119953778 49612552591969158 125472592776070526 159109831679873310)))) (.seq (.seq (.seq (.w4 250445648328725250 195309091744549139 200768076692130905 69454665717713730) (.w4 85359135734041430 245097718439414830 33706639220998334 81702860118495614)) (.seq (.w4 157279290990594050 49049748502417706 54684509328704878 257340574160460750) (.w4 245801311369497478 162060727568370026 78184530428105134 167834658262418810))) (.seq (.seq (.w4 171350943790468590 99712593413111898 12174525201585462 70375189446934) (.w4 6403755594552042 155592773082092818 157281850773146698 156997386425798946)) (.seq (.w4 261983524148939558 245801191190631170 49470741211840602 154181747612914414) (.seq (.w4 107739402982722330 13445792503864331 250448319817256138 191094319917109674) (.w4 15270165670467373 108581156272278294 235808812162684338 14432574027006110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211121265508790 23996482669182978 154886311249642150 250447095873474862) (.w4 261983523968058830 100280685441258282 228808827263978902 2604483448865229)) (.seq (.w4 175716769412615326 116604524612617914 117874627986260566 22589962519649230) (.w4 118998771392516906 30336923856739474 168680702497590678 157278930121726438))) (.seq (.seq (.w4 14397390824083754 69595420503244806 172616125067236662 159107362047726366) (.w4 60591003113069518 20480420574070662 92400983873882114 157281262256198330)) (.seq (.w4 159108517470736670 54538944515737502 175714015378643918 195273980312617342) (.w4 157556646858785454 154604930741372158 155593288479480782 101825413324505671)))) (.seq (.seq (.seq (.w4 23433511233325890 234262933109015206 20483096429007594 156997386425667958) (.w4 48485909475560254 261983523971466590 172479016967541546 258752853955513222)) (.seq (.w4 159249413964110798 171349393209624750 49470741211847498 107734644120950322) (.w4 167834658262156658 191089376532303342 197103589043670181 33709233415192586))) (.seq (.seq (.w4 157559223947693266 154604930741372158 155588461159187074 23855500450893087) (.w4 85359135670998498 118011946768734722 191051773969632542 257487230048732914)) (.seq (.w4 78184534687816038 49052243860325754 103799122729436526 49470741211847498) (.seq (.w4 258749160286918194 167834658219564042 100001628514356718 13445792503993655) (.w4 250448319817256142 25793751683891842 186835159776034870 99712594264130330)))))) (.seq (.seq (.seq (.seq (.w4 12174589700019174 211881476948246 118149849493602306 189785385821344490) (.w4 154323455626644906 100420989121532198 261983524063878094 114596126029716626)) (.seq (.w4 67767173021239078 20480420573807190 257482054770034690 252561319201806694) (.w4 245802969164094610 171353147113411330 199925245106000682 49049108537086378))) (.seq (.seq (.w4 49470741211841902 170504968279492782 99998690729988770 41448527132199926) (.w4 44268414779462674 72866296431542 21186530359971222 156997386428419142)) (.seq (.w4 105068178045079922 122235252671971970 181521314682835262 69883062879980501) (.seq (.w4 115196728755291762 195273980387986742 18648453799154954 33707665696030738) (.w4 159111373624512822 48907774051944178 22589842247452750 76775552438344982))))) (.seq (.seq (.seq (.w4 115199305953116542 155025974885810442 246963963396034874 236376151511075797) (.w4 262686597181148362 24277218888974350 51164418558591658 190349959164795754)) (.seq (.w4 189510185852013446 49048923990989774 125472592776070510 261983524008825118) (.w4 169101248524913506 168397260422319506 107734644141787938 191757265392014603))) (.seq (.seq (.w4 195414756444280130 32721635876734578 33707665696030738 49048730717461454) (.w4 125472592776070510 169101261345198366 159108470195950350 108549632364188338)) (.seq (.w4 64389005202620882 65516408461920062 236368715906780402 211121267212410) (.seq (.w4 65514011668841138 165444457476063614 54400882770907738 21043813000350922) (.w4 189506144088556078 155308974677363490 22588463613285070 3206633564609486))))))))
def a13 : List (Nat × Nat) := [(1492,526794492831375121133165372175495820689554),(1471,33233864267472104547048765913785696275),(1690,47866732330170101129381720006723548516000456769555),(483,4178636939199577397201659962327059),(115,6490846480831644705339814128721952),(1387,6490846480833932385337228195635232),(1289,386275982569302298714301530131),(1754,1477497078449009190867416564642038452097235432964788322323),(1360,58988305854144389884119456239298281491),(465,49328401228535840146334084177698085927467432181779),(22,735081031135537706501446296828420894752787)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62559288940363865 167834658262156658 107737599053860334 106329103215788123) (.w4 21606243153546434 6685926425165998 33714524758805566 168681741878234466)) (.seq (.w4 171214655856774022 120264923440942422 155027065886408794 159109831819989290) (.w4 84795829280900558 167834658262680962 107737599053860334 188659893943697499))) (.seq (.seq (.w4 122377407281038174 641215004083114 37648448616595458 223567373796049498) (.w4 37084742742646190 233276125946909370 154604844831411574 159109831819989354)) (.seq (.w4 170504976869689706 99998690729988770 261983523918646262 197389475129491735) (.w4 192465995114780139 207138393591054526 168677640050383637 207095224883679614)))) (.seq (.seq (.seq (.w4 261983524059681142 40885396980076870 27096774928827326 110976657121018242) (.w4 103800217726159946 157280167088167754 159109831830737194 170504976869689706)) (.seq (.w4 99998690729988770 9786003529993206 493743202407915 243976010261398274) (.w4 22588781379655006 44969404058803478 121672783751876014 208473725977692954))) (.seq (.seq (.w4 229196473769069366 24705732070935314 121533523545752622 102950844999210382) (.w4 154603182688899446 199920692581305838 50878279277547946 74803467607672426)) (.seq (.w4 48767826830230882 49189257639036262 207096337261465926 255090324794573442) (.seq (.w4 266034512606469398 9922841298274582 179373633549308282 255094340631858374) (.w4 21043370542170498 261983524108571998 33707876184396779 168674706721806434)))))) (.seq (.seq (.seq (.seq (.w4 248230493317042550 248194316689408281 171214655985617798 36808726592295914) (.w4 255092721528537474 159109831819985174 170504976869689706 99998690729988770)) (.seq (.w4 261983523918646262 165301228868370711 20762295057980274 200627248939338582) (.w4 80572626658597250 102531999932288410 154604930605318422 48344807014472982))) (.seq (.seq (.w4 154181747612914414 22623647990221594 99574867710905293 37936357386163182) (.w4 33714524758805566 27099828592774498 245801697853772474 36803942091002626)) (.seq (.w4 120263866878726470 154604930587230850 159109831830739918 84795829280900558) (.w4 167834658262680962 107737599053860334 27232757915877467 110273154383416270)))) (.seq (.seq (.seq (.w4 172340950939405662 171353147113411330 45672985165499734 3169804018457958) (.w4 84095504939031502 49330875568424306 125472592776070518 3205065750679838)) (.seq (.w4 72270914564721609 95071688869874522 86908369203434342 95915332139158418) (.w4 250444871097193246 199925249512507958 110557446917522010 156856636005357778))) (.seq (.seq (.w4 233277534611247478 203690480944614774 212384025351234 37648431354544130) (.w4 36951749159491346 21189141812019586 223569495480405062 157278930121722758)) (.seq (.w4 121252465283502378 85360801293242794 261985929109116926 27514291892228522) (.seq (.w4 236373974058729546 10485074090593482 493858964309190 23996482646507526) (.w4 159111725900563110 259035247048231714 22453867942448542 250449294946536282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95914361446931734 67736851717623206 118997061902468794 250445476545364566) (.w4 188806273999802794 172621648459532710 236371779307770654 250585905011033614)) (.seq (.w4 68614381148247602 43000871307348259 70375207404710 267332008069895954) (.w4 122512398112069886 54539511431891234 91978771444473018 122941697395854214))) (.seq (.seq (.w4 157277843568663506 250447156005376298 68614381219945750 49612552408597874) (.w4 125472592776070526 3169881378591006 95211593167707559 81985877165377987)) (.seq (.w4 118855014463638394 35396777646556322 168677021753741694 95920241352446326) (.w4 167834658262156658 104922849286753774 3170319517027318 72416294787521087)))) (.seq (.seq (.seq (.w4 22307611545371766 156290280085722178 30473375109153682 82404460395565434) (.w4 24002955275211454 33426431277597618 211116993086318 6544497219534870)) (.seq (.w4 29344412720627914 154323455710403182 250445425133818222 89581977729309974) (.w4 74803467607673510 167834658261632354 104922849286753774 3170319620836342))) (.seq (.seq (.w4 253683039057578898 101825413429003654 23578844483359242 164879188240174234) (.w4 248050233407766870 91129368642521922 205407873981811050 102955397864560418)) (.seq (.w4 74803459017476178 159109831631766882 170504968279492782 99998690729988770) (.seq (.w4 5560159435031214 108403770918109202 54398593576010210 101827165675920046) (.w4 207799608099668602 28928913379754654 49048778019904462 125472592776070510)))))) (.seq (.seq (.seq (.seq (.w4 122093059038843166 33706639220998234 154604930741375358 207764437914030406) (.w4 229198569876294490 184579571926897150 81982556991326522 352580329737598)) (.seq (.w4 154604930731017150 84098644468243406 48907774053385638 3170319620837702) (.w4 194154746244565282 48626290502732654 199919077575166030 49189257639039402))) (.seq (.seq (.w4 154181747612914414 42855863380052762 118858798286831618 58196478347511746) (.w4 106471421228028422 13440814548718334 155167811964705674 159111725900566826)) (.seq (.w4 74803467607672382 167834658261632354 104922849286753774 33010153574206242) (.seq (.w4 211125591016646 23855736590893058 121811253481871935 121529791395300907) (.w4 13448000116949814 48488920442932034 48907774077896030 154181747612914414))))) (.seq (.seq (.seq (.w4 35398658889550618 118860142681168779 22309999329086738 250448702069080702) (.w4 58478970121985302 28925262637632206 248050345284930422 194154746109429290)) (.seq (.w4 168677021753743138 84095504939031502 48486347559077234 48626290502731102) (.w4 170504968279492782 99998690729988770 3170319620836342 50038062311246114))) (.seq (.seq (.w4 113506328453515398 12596402591435974 13061397359821182 33009553149859589) (.w4 633411050734446 23433519830859778 250445425133818222 170367920366095166)) (.seq (.w4 156288987486000903 259035089233182866 118859665882025350 102246470358207762) (.seq (.w4 154323455784326918 57780734197698858 82406547616107174 28925279822355406) (.w4 52287681345424766 204422428162693363 30472863927305106 42468832237388434))))))))
def a14 : List (Nat × Nat) := [(1763,39879375454555630895518119976874934291),(22,864780197420072979),(1897,475417941303989214070945611795),(624,1262775918316568367876154048638),(584,40047050330359263342553046520506351635),(394,347128892908867754603545708256022300786707),(121,29232263082501688685031269348313363424116390232083),(167,328065436306303076837906038874362152747027),(92,66466288362527902045492623623936278547),(1473,1360999723439283669109867957081029816692724417199186640915),(1596,225446227978416733219012985674697369595633821244442466636886442003),(301,19165850731504094630619618938755873469469875542562640911966433917447448290184649290148518394528979540264312094739)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 24137430627714233 211117009994658 35400630157902538 28921951350755706) (.w4 82404460395564414 156997377713966458 159111373573525874 95915332139156942)) (.seq (.w4 48486347559077234 125472592776070494 107737749327253790 104216206877597094) (.w4 24701908498221346 28929295589643698 56229482291727230 253717567394482446))) (.seq (.seq (.w4 97321757928527697 250445412215752986 48907774077899178 195414756423795059) (.w4 26952111872476786 241859068115356542 102955741430748558 56229482244676558)) (.seq (.w4 74803467607673102 48767826830230882 49189257639036262 154181747612914414) (.w4 13056462306872090 254139530710157189 67907803176307205 184864946660513458)))) (.seq (.seq (.seq (.w4 171772619322235958 72269097667990286 116463898821068298 102105681327751766) (.w4 199925245179658910 49049941775946154 49612724240713070 49189257639036286)) (.seq (.w4 154181747612914414 122097920949029658 27097499576664154 42578242187497874) (.w4 33426315313484850 70383777284802 29343961749455050 154323455710403182))) (.seq (.seq (.w4 155588495421149482 238093734943326594 28922071567369093 97045832096484590) (.w4 121815681477446962 17100289903233870 28640819955696274 38069509927928746)) (.seq (.w4 194154067707888706 205407491708753698 199925245249129326 48344806935957930) (.seq (.w4 78181158738004050 167834658262418810 107737599053860334 13581264376765862) (.w4 28683258410634626 22308045143218897 28926358005158962 3169795482524318)))))) (.seq (.seq (.seq (.seq (.w4 107735636354204034 243968721856004787 157277254961665186 154604866304151842) (.w4 261983249182691694 92255861190726819 173183297107465350 54397244768064306)) (.seq (.w4 121528605926821170 171634609133650610 100423462905384314 48488920385133518) (.w4 49048777849767262 49470741211841902 170504968279492782 99998690729988770))) (.seq (.seq (.w4 3170319620836342 94758780122762626 253682477637110690 122092698195400418) (.w4 58477180373998635 33003110906793342 211125599929426 219623524230825026)) (.seq (.w4 205407491708753294 56229482152790894 48344806935955910 13582651582908498) (.seq (.w4 82264774976150806 254102168841690534 54397244734639302 118853455411485646) (.w4 238060577652146734 49049108491341198 125472592776070510 251258304549687582))))) (.seq (.seq (.seq (.w4 117727594278093962 184861506369029926 121391321579066650 54397244951697506) (.w4 116463898821069890 20759378699944538 121667973369236310 261990477581453602)) (.seq (.w4 49049108636571186 49470741211841902 170504968279492782 99998690729988770) (.w4 109672199285967862 101401744960850298 31737529877043823 97327409958683446))) (.seq (.seq (.w4 204424103256460378 207799608173986426 227645694256814702 250447156100930338) (.w4 49049941795478806 159249413826610542 78182726503831090 43282006837757306)) (.seq (.w4 42010344307491746 168678688041140234 155590011544865670 107599558769547887) (.seq (.w4 28928827413666575 96901284861248254 86911994064210298 13440814548720398) (.w4 52291972238871362 172479046969657842 24137477873142674 168678688041140234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155590011544865670 116184159004164439 42577872707198178 159111373595673398) (.w4 63264775076547494 40187148090019038 42716999695139842 26952111665382586)) (.seq (.w4 108826490255380906 259028573646553586 87896800015223302 238345883725007270) (.w4 23154437148972098 258747536652310290 32722202668636782 157556646858785998))) (.seq (.seq (.w4 157138123916776122 89581007162514382 48907774088906346 155586803104025098) (.w4 162064451419181866 99998841123180974 171349393209624750 85360805561207686)) (.seq (.w4 171210249119930366 123079703303848279 95073741899765498 30476007843365498) (.w4 41870727814120106 70392366695278 245094531398435002 157138196931218506)))) (.seq (.seq (.seq (.w4 104927792883764006 33143847313444282 28218573179781814 123364313532006898) (.w4 102246470527814938 54539532713531142 86905766507388090 123643675495565878)) (.seq (.w4 154745595204672110 250447151708311842 95914361481665814 171211902716151154) (.w4 159109831735054846 49189257639037722 254073616961049350 68049923597731846))) (.seq (.seq (.w4 102108215573421262 12068886038643246 67768594694215333 60592666478188002) (.w4 28927843922676090 124204495042579686 32723559897439510 157556646858785118)) (.seq (.w4 154604930680951482 72270767407075654 114811672119282878 108054743616654333) (.seq (.w4 254105188121512961 104500340566592510 169805116292794818 28927843866186454) (.w4 199925597523608318 95914361462133162 49612724207289714 352219561002366)))))) (.seq (.seq (.seq (.seq (.w4 103799045327094718 119737166448628086 119278545469119541 176136061290876234) (.w4 91974600889407486 258747536824670534 6685337975062870 168678688041140234)) (.seq (.w4 250447078693736822 48907774083008414 162064451418263878 99998841123180974) (.w4 171349393209624750 19633513228340102 72276453769577046 119137803721573898))) (.seq (.seq (.w4 21040900911074746 250449625560580654 171208647131072414 13582295286323823) (.w4 352047959444562 157279290902119358 10102663119835434 181910576050799665)) (.seq (.w4 110690449089037122 10066490834359570 156997386425667958 201927859601874198) (.seq (.w4 124204640987978989 117310445465534807 250445455063974274 104362419273571606) (.w4 103238852635727862 166288916740115746 101831366213176206 23154437149098618))))) (.seq (.seq (.seq (.w4 12040002449643282 353164445811882 157279290902119358 79313569916195114) (.w4 48344806951159402 172479051311811494 250444025069112198 159109831735054846)) (.seq (.w4 49189257639037722 49048610283918086 43137192499447150 35682504570247890) (.w4 123221342736158122 201895823354828562 154604840483098998 49048610505429358))) (.seq (.seq (.w4 171211902768317806 254072513279495046 109708275985483782 207837253700355982) (.w4 119419287252442165 185844981033243811 103801892976918870 115336577409520803)) (.seq (.w4 12601676827266362 21187333757666830 201891043062776406 171214655895575150) (.seq (.w4 267051894722204078 52288832570727374 84795829280901022 49330875568948610) (.w4 248743286 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1805,8965456465265476383211903159320634),(1731,66466552018990215565035699662298963984),(767,74959747180668840564850707),(71,39880004238962695118197580533093105683),(85,2832521348508094203158675319849942111045812243),(89,990424574393779316179935166483),(1897,526789008751623452395570893557797772066835)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125472592865989357 3169881378591006 95071143467851175 118996666725370426) (.w4 6685625552011434 33707648516161538 155027065892968974 170504959689296550)) (.seq (.w4 99998690729988770 250444875327146998 122230605387860398 267054123753607858) (.w4 43136238841336234 29208880732242846 165019745470323170 154744242161653018))) (.seq (.seq (.w4 49049748624707894 125472592776070510 122233796527198494 267054123765142194) (.w4 19530506935538090 106613919548118101 101401770608888174 23436307335941026)) (.seq (.w4 22309105976934914 250447095874128722 85077407439330582 104500339273468806) (.w4 92120591097730738 23436423256672262 18648453799155150 33707665696030738)))) (.seq (.seq (.seq (.w4 57778840123939342 90425328815114918 167834658262680962 102530311984713198) (.w4 171775342407783118 122936857043863846 159108470195945562 24172258726711986)) (.seq (.w4 261985946298030953 246508825712591402 24142279760089682 49049748535580210) (.w4 125472592776070510 122233023433085214 155307570287284914 22342173061356966))) (.seq (.seq (.w4 122655476564434109 204985713200532378 22310523366476350 165019745470323170) (.w4 24142288373220878 199920782713225770 49049941765851634 49470741217084782)) (.seq (.w4 154181747612914414 82407041599474458 122941839129513362 3171449197236542) (.seq (.w4 37929103308128811 33712484649343482 87330422799146074 48907774243574334) (.w4 167834658261632354 104922849286753774 168960523859201014 230040563758991654)))))) (.seq (.seq (.seq (.seq (.w4 122941839039991194 255403453777776958 122233023585130977 155307570287284914) (.w4 58905348934570410 97041402897468198 108579507103795714 54679329822283882)) (.seq (.w4 22451226665620770 229760072283259538 122514442494741814 261987552741491242) (.w4 49049941765854770 125472592776070510 82405087322640670 122941839129513362))) (.seq (.seq (.w4 3171449197236542 87893750707159595 229753952001655222 117868331566564006) (.w4 92255422987437862 190352497593746862 54400882788997646 118997061938120710)) (.seq (.w4 19633521742908658 82402394380108366 102531999877107110 155167807771972274) (.w4 159109831830739918 95914692155737442 167834658262156658 107737599053860334)))) (.seq (.seq (.seq (.w4 256215850163601498 83109002407511698 172197576364334266 84098292279741814) (.w4 122372738671774194 182016577025412506 102530990605273214 164313670035772082)) (.seq (.w4 74803467607673174 81983325781034338 256255424965447062 190071014026845021) (.w4 245801723683736978 199921353976650866 48907774083010986 170504976869689706))) (.seq (.seq (.w4 99998690729988770 22026862282080346 256251069969139006 7112051378553801) (.w4 258749645711676090 157277869236884226 155311461438393114 248335006075162950)) (.seq (.w4 84095354545837858 74803467607673330 18620056588977506 157556174443447434) (.seq (.w4 119278545558896898 155167811964702122 27239710331736362 109708091254702154) (.w4 168679869339467778 154604866304151926 214665844664507670 108719986781782482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196261947347110986 59183264271502130 174728145214572170 72411643394071738) (.w4 165721487150877530 176135670509541702 171212413932344514 246506940137410990)) (.seq (.w4 99997153256475046 101268265909948726 84095504939031830 49049941771880946) (.w4 49189257639036270 241964888726114622 248338520371305178 199925103482834302))) (.seq (.seq (.w4 48907774083008854 84795812100507726 48767826831279490 49189257639036262) (.w4 154181747612914414 123188405673593626 123783846077202718 259452727381265794)) (.seq (.w4 46937393566650686 267052594686394994 167834658364791758 107737599053860334) (.w4 188521109674754138 199780371653918774 250448955547388282 352644815717838)))) (.seq (.seq (.seq (.w4 120406068953023422 103798637270340354 120264932029960566 62842747097551274) (.w4 117586448553807042 102247995213676874 101409355535948750 90291003768080395)) (.seq (.w4 87894248804647714 49049941765854898 49470741217084782 54539472769061642) (.w4 199922462115175374 49189257639037722 120264923407913734 72413059649737130))) (.seq (.seq (.w4 110268623297513478 228633227574448850 26952111827780486 48907774232825186) (.w4 199922462115170870 49189257639037722 6685406536995590 168678688041140234)) (.seq (.w4 155307484314144094 155590011544865670 121107261020245338 120267642113005235) (.seq (.w4 260579141663166890 258749551171142398 6692673684311402 168678688041140234) (.w4 155307484314144094 155590011544865670 254070039304801626 118715578335823378)))))) (.seq (.seq (.seq (.seq (.w4 250445725829503390 157556646858784958 120124671251124922 154604930680951102) (.w4 208683366431396166 171490835094113581 169804953013262122 28927843866186454)) (.seq (.w4 68617168579789566 162062024647837042 78182726541840814 32726695211107706) (.w4 157556646858785118 120124671251124922 154604930680951102 102109903374324038))) (.seq (.seq (.w4 26286421850656106 186973118407052481 86906200161459386 89587054325599122) (.w4 120123142176179570 120827989325582654 99572668517748075 106332921473207358)) (.seq (.w4 175150898794925250 35678080752223270 155027065852464486 49048610516179918) (.seq (.w4 352047767160174 120406068953023422 103798637270340354 120264932029960566) (.w4 9078123236004266 102247990866412094 86911105012010178 250447095874128786))))) (.seq (.seq (.seq (.w4 121107535833406742 157556646858785298 120124671251124922 154604930680951102) (.w4 187009793224675654 59180300686134221 175997561492933494 120683833043524794)) (.seq (.w4 6688718024283330 168678688041140234 227646561855932982 171212414000632318) (.w4 120124675594326446 120263879763628358 157277431037500838 250447078694261038))) (.seq (.seq (.w4 49049581082973746 49470741211841902 170504968279492782 99998690729988770) (.w4 18647994249153527 355041431326006 261563738173015986 234684982591554494)) (.seq (.w4 94513218656735542 48486347559077234 125472592776070494 164314305545441566) (.seq (.w4 138106643867307426 131522814273325046 132508393416229122 134056535853829834) (.w4 136027019606822646 138876902207328074 0 0))))))))
def a16 : List (Nat × Nat) := [(1562,1025091429851330033128922366105),(1751,7849923937065151072730826880385043),(765,105563988164627),(1858,5192881237265141657660511005966355),(986,1457834658496370876224642785824948059168625804605497363)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137293592578821993 138700941693488930 167692821346324226 140108243564302046) (.w4 222580377381572290 144471041282608802 145878390397669002 147004273125822070)) (.seq (.w4 147989409775554150 148974546425024074 150663370516794926 151367036484783646) (.w4 151086274450230794 157696435160551054 106612163007156614 186413681930212666))) (.seq (.seq (.w4 63127586222050374 166427154543216406 144612161046256618 233280034302268930) (.w4 159249693062400866 151793363547525918 153338164482478314 153901135911391498)) (.seq (.w4 98307736362357602 156997455133347234 125752787811110406 126176262996168994) (.w4 261985925035659558 157278998883799286 50457273789910662 48907774083007910)))) (.seq (.seq (.seq (.w4 59885276661614242 167834658262680962 107737599053860334 202701491658756674) (.w4 118853004358385666 70863440755891110 102956892522351446 208367072134367606)) (.seq (.w4 159111725811043722 170504942508902478 99998690729988770 155307024746220534) (.w4 27239710396616634 63123982707523658 98307736403511062 6685157626023006))) (.seq (.seq (.w4 168678688041140234 89587406563774838 167834658262156658 107737599053860334) (.w4 234226998336228230 58763520300778126 3451223119039506 123075820503503774)) (.seq (.w4 57780381957689654 261985925015866358 170504959689295270 167834160117254938) (.seq (.w4 216354080298958898 23014180840213374 70383882535034 6828862768350998) (.w4 85224007594475702 151789150128114410 49049748682513358 141657021626385774)))))) (.seq (.seq (.seq (.seq (.w4 162064477188068126 78184530428105134 167834658262418810 171350943790468590) (.w4 219342653876968434 124061717428240458 250450033728359862 49049898811071766)) (.seq (.w4 141655449668355438 162064442829247274 78184530428105134 167834658262418810) (.w4 171350943790468590 219342593770101746 17384122798637882 52291972238869990))) (.seq (.seq (.w4 167834658262156658 107737599053860334 106890176098636979 198231606413691766) (.w4 110833772193843754 94509954481196486 107736039882820082 159109831735054846)) (.seq (.w4 170504968279492782 99998690729988770 99014154396078854 6690719590975126) (.w4 168678688041140234 84098292330598774 103797185505068402 172197584912060742)))) (.seq (.seq (.seq (.w4 159249413889397506 49330875671057970 125472592776070518 251714227139318046) (.w4 141692841694661462 20058727847233413 166424006424988878 91552457221540450)) (.seq (.w4 123500524115134838 176137598894018490 159249693062402558 104223791835714334) (.w4 68614381219945422 48907774083009150 170504968279492782 99998690729988770))) (.seq (.seq (.w4 103935740265204726 36527062782640494 169237858392278070 234680885111231170) (.w4 159111725781421430 176175832694460990 106469947957778089 101401766247206042)) (.seq (.w4 38073083509671930 6825770333176462 74387757910655158 167834658262156658) (.seq (.w4 107737599053860334 166565666246988094 115055505981772662 251008559717220410) (.w4 243127015576640678 62561183207721814 107736039882820222 171071375786841890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 48344806935958078 154181747612914414 155307540137446170 12877757377975159) (.w4 44403825574253282 106471107733165698 115055505969711710 121527519152903178)) (.seq (.w4 243125671230377266 58337851604272690 169945149474540322 240735195534267106) (.w4 162345651521655102 208367072138695182 159111725900566818 48907774087595582))) (.seq (.seq (.w4 170504942508902478 99998690729988770 251712204269620214 79734678612644751) (.w4 49049581168037270 159249413829231982 49330875671057970 125472592776070518)) (.seq (.w4 175328955334463774 62985998284430581 59044807399114174 636572163179434) (.w4 38354008563580934 225110448207889458 168680702512661342 122797197576307734)))) (.seq (.seq (.seq (.w4 157138192633762166 52288832628530126 167834658262156658 107737599053860334) (.w4 29945029691642666 257904834088082393 26951759475575902 48907774068853630)) (.seq (.w4 154181747612914414 175120491587767066 175395674362283006 98027137618871962) (.w4 156432568104851378 222297901552307062 250447091578898174 159109831830735678))) (.seq (.seq (.w4 48907774087595470 48344806950110902 170504976869688998 99998690729988770) (.w4 172478651895712758 244393764643343806 1759331590310990 260860196696686982)) (.seq (.w4 91551314683169150 123782003410797314 159249413881928982 49330875671057970) (.seq (.w4 125472592776070518 37933982327574814 33706639202386110 157277310932554110) (.w4 188490643220402474 1762708365444874 124623232972950286 216527776309644382)))))) (.seq (.seq (.seq (.seq (.w4 59326892376001274 6692901467396370 157556646858785846 154745668229727262) (.w4 261990477611733302 48907774077896142 162064477188983798 78184530428105134)) (.seq (.w4 167834658262418810 171350943790468590 251714373102932294 66783409833610118) (.w4 71849582341723818 23011741244658738 6403764026146830 49049284826045390))) (.seq (.seq (.w4 125472592776070510 181941675961946398 2046446748503245 59044927844059918) (.w4 49048610505427734 125472592776070510 102530548157452574 6514661314858058)) (.seq (.w4 1767093612119242 156998219605016966 181943613002161430 123081824916018681) (.w4 123500906452423730 154604840536446986 49049581168038254 102532485194909038)))) (.seq (.seq (.seq (.w4 159109831735054846 170504968279492782 99998690729988770 176133879502148358) (.w4 65062512969849842 231835380022837506 43699353085346022 21890643022646298)) (.seq (.w4 10203783592611070 101403295349019698 70866932651592918 52287067269041122) (.w4 102388015325316670 54538836999736310 159109831735054846 171349393209624750))) (.seq (.seq (.w4 10626356839646238 33847381018608886 171208775936838418 32722391637761302) (.w4 168678688041140234 258750620571603318 154181747612914414 103231770288004046)) (.seq (.w4 29907246849659234 250864910183072867 26951759594194018 261983966456776166) (.seq (.w4 157556646858785846 155590011544867514 13722017907049298 183735829836791882) (.w4 80292899730294318 123782407047415230 353001218442726 49513406))))))))
def a17 : List (Nat × Nat) := [(163,155351653644794928220725267),(1788,596758129304777262426900135955),(1078,3178200589779923749323590803417157582320828435),(1282,316946806011851064891538792493),(1251,581892270732431071122831966227),(1245,76471974411378847832604691),(212,39880917039009073213591801762062532627),(1832,2676309952719981925817987984943201645100269587),(367,911196409186092193139652943917),(1853,179610789498476724403945422734629280652881654377086995),(1538,581880785715783803261157638163),(1292,1427420576753539835499235693822985625420324879),(377,6253706646514841325664039893887281460975626656486835316947953833429484720285318086675)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157279290804867453 56226222422298922 29911464407401842 258749160193067810) (.w4 159249413962139150 49330875671057970 125472592776070518 53168815442039070)) (.seq (.w4 204285551832795329 22873477758257030 41870753754712922 37647280285352282) (.w4 183736310785573922 101263687477168918 49049434969802190 91551400572814702))) (.seq (.seq (.w4 199922462115170538 49189257639039402 107738316235805446 170367916071126038) (.w4 154603259986908434 27800363528032630 167834658457587114 100001628514356718)) (.seq (.w4 171213762440924590 103801579375100754 40602905201640483 104363511260452710) (.w4 98026510539623858 241437770478983278 99572909189172186 169945711977891374)))) (.seq (.seq (.seq (.w4 123077727517738974 53132170802697490 100277240958092814 162060130666616842) (.w4 171352751987559266 154323455841997710 261990477613961514 94506939418220082)) (.seq (.w4 54255794307794330 78181150147807742 167834658262418810 107737599053860334) (.w4 191727326231466558 222720808886698814 5565124471624590 33988114175820706))) (.seq (.seq (.w4 110554466253734846 84098292299536910 171069704938915186 170504942508902478) (.w4 99998690729988770 28218009250795946 193869607508446218 6551145920790534)) (.seq (.w4 189086555908674898 219340949799897870 50596928861964422 155027065884183318) (.seq (.w4 48344807052483534 48907774046569934 104221128949435382 167834658410662314) (.w4 159106782303555054 98734285706071106 13165786412420486 227326630862848082)))))) (.seq (.seq (.seq (.seq (.w4 918511074216694 58763520491094818 3732586637495306 36102676911161442) (.w4 32018566823611274 33292308108084102 25403818879288046 7107245309886486)) (.seq (.w4 1760071161413826 103518283267382194 89587406653033254 107736039882819178) (.w4 29346422855240582 208362764335254594 154181747612914414 251714012446001946))) (.seq (.seq (.w4 121528631730930039 250443273353494902 107736039882819926 164316238381652978) (.w4 170504942508902478 99998690729988770 165865981601223082 63826794054359254)) (.seq (.w4 164456769610515870 220187431033604522 99578501172758446 52847015034028130) (.w4 193869143855013126 155025502401530746 56226222422298938 251710490470320238)))) (.seq (.seq (.seq (.w4 48486347672852258 125472592776070494 29908496632582430 18652873415662542) (.w4 33706639202386850 33988122770347470 169101261405100558 122337035784883574)) (.seq (.w4 49049580964485306 164316238381647214 170504942508902478 99998690729988770) (.w4 250443273263190442 64390953963981814 204846534656593202 41312674202065042))) (.seq (.seq (.w4 3026227535742150 5699870426071062 28218010301300882 98729184293230054) (.w4 154886946809648186 199920666811765038 66501222847812010 104219316366280066)) (.seq (.w4 63825333743456994 49754011414760202 219347370695003290 52291619918646038) (.seq (.w4 167834658262156658 155306870117961198 5278903531766031 154745595062584210) (.w4 98734161142844286 103377245058436486 108438524842547414 261983214783759750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171634385802037358 102954487330441642 219342410230596406 50035688339080606) (.w4 49048610505430102 76775587754739054 125472592776075042 29911571829166366)) (.seq (.w4 152876477934014782 153197405539340542 98731963207323870 49612724324733126) (.w4 197280722166809982 118854468985358213 43001915000818522 70375189447002))) (.seq (.seq (.w4 103372666627228574 166004924993575126 149678903883929062 147567772836892814) (.w4 145315900006797398 152778538785639206 75929968910734898 146020094216311362)) (.seq (.w4 155589831156109810 170085878368375526 103515079218502330 99858202259820618) (.w4 50035688279704990 48907774048277590 144049236939966598 141938105793974258)))) (.seq (.seq (.seq (.w4 139545491180294062 137715856585593498 135886204810235706 12459363096137474) (.w4 132789889869350678 130960238094257838 29908496660893314 129834303805397966)) (.seq (.w4 128145406720282206 164316238339051058 154742343813105742 126597247102160426) (.w4 125752787811110406 126176262996168994 140249625289494822 171633780157911358))) (.seq (.seq (.w4 125472592776075042 156997523814027550 121809157413441455 175013919482119558) (.w4 48344807009881582 63827631545586238 54397150288843631 177652748481267702)) (.seq (.w4 103372954381123842 165723454365702382 12459577882120814 183176534847589574) (.seq (.w4 99854792088291462 68611121397570510 107736039882819694 29909372872629234) (.w4 170367924575473982 102954487135935162 125472592776075042 170262032091517214)))))) (.seq (.seq (.seq (.seq (.w4 183206127127429853 101825615324449801 115054823089047606 258608727659975766) (.w4 25403818899603606 32721468190294026 154882574480376734 74384618300313902)) (.seq (.w4 167834658262156658 102389574496357870 155307106430813818 5313692763360126) (.w4 118853506856719629 223005278415948630 36099554459456242 154605252853304122))) (.seq (.seq (.w4 56229482302479310 106472658120541594 85364224227643710 73678021132426) (.w4 73963737125947246 118855001535611530 70580604227624022 5280741854480130)) (.seq (.w4 154745595216726994 56226896732164386 102388015325317618 171074098742758278) (.w4 48344806935958078 170509825922632558 99998690729988770 250443273263190442)))) (.seq (.seq (.seq (.w4 87082293874592758 155306475044801917 171067329830781834 84095504986085154) (.w4 48486347559077234 125472592776070494 164314305545441566 118995215163360083)) (.seq (.w4 216103034147115642 188096544472110458 155027065842898174 102529994060531614) (.w4 159109831735054846 171349393209624750 250444162314865422 172619784460633878))) (.seq (.seq (.w4 48907774048275222 154181747612914414 67768730993920794 20202214236391851) (.w4 216073614637859998 69174543708394094 209209907901827650 31878705583426762)) (.seq (.w4 59041324180507406 52291972238871318 48907774083008414 172197585014557686) (.seq (.w4 159109831735054846 170504968279492782 171350943763731106 168680702496412046) (.w4 103798684546701798 29909845303169398 41587951626257291 13861286))))))))
def a18 : List (Nat × Nat) := [(1788,71030369223969925522259987),(1251,106390195055573521653825565),(1364,328071251841043921138979302650336015286291),(1595,73444917864751867553098986429134356499),(1301,6734265105730709440099676890439697),(212,596758130706882934966113796115),(618,73444917874654481837149642256892248083),(1486,15712570021884126104529974830771378663127381016580),(226,40047760140413849826139548023632691219),(105,51346542821363533875714828846638784516)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69180358952946997 258362046290004822 60308206434849685 101406714201576594) (.w4 217087689763654814 258325358587742990 29206402584872462 266353820827585398)) (.seq (.w4 31880294552634126 74382853058003806 48907774046570046 48485909482505690) (.w4 49470741188642142 172622211169848310 159249413889528578 49330875671057970))) (.seq (.seq (.w4 125472592776070518 261983966456908570 154185037558651090 154604930680951146) (.w4 174691381332740962 31880775641795326 48907774077901774 162064477188983798)) (.seq (.w4 78184530428105134 167834658262418810 171350943790468590 66644415930008402) (.w4 175572273822238570 215965237646429022 175572123470208150 43421279806359546)))) (.seq (.seq (.seq (.w4 779135076729486 7109955516170242 189086555908669622 59041324180507406) (.w4 250447091578899222 74381671856938262 49049748485506510 48344806921930094)) (.seq (.w4 154181747612914414 104924812043553562 172479047032703890 110690917303651170) (.w4 251716859888997122 108685851550221194 123358644100207730 88458590322099930))) (.seq (.seq (.w4 115337543599327710 31741893548116858 33292308108350402 774831448982254) (.w4 6825985081147406 1760071395770550 43424509611283770 101268265859484746)) (.seq (.w4 50456298836532502 49048777859335590 125472592776070510 104219398017716510) (.seq (.w4 102532523908731678 103801759696094034 43460381108405046 221315887380497601) (.w4 73292253292855946 166040117955463045 92396873532114821 257481423296336494)))))) (.seq (.seq (.seq (.seq (.w4 63830058156361762 68611121397567778 107736039882820082 172479016967539602) (.w4 103801759696096098 54543458316387126 159249413962138834 49330875671057970)) (.seq (.w4 125472592776070518 29911945491321118 56933281221216207 170652062340286382) (.w4 154322175709087778 50456105562999590 107736327693338218 101267617459144206))) (.seq (.seq (.w4 48907774046969110 154181747549737710 116711530521498274 31742894277728970) (.w4 202732354153546946 123364266224845450 166145683894244242 63123368507804114)) (.seq (.w4 70301633192202770 257620855090644494 261990477611469694 48907774083008414) (.w4 107736022702425606 251712199919471494 172479016967539602 199922462115171170)))) (.seq (.seq (.seq (.w4 49189257639039402 154181747612914414 31877953952615194 157555641867863251) (.w4 123080673947615434 85359986166664270 63829585695282430 155027065886410382)) (.seq (.w4 52288832617779498 48907774083007898 154181747612914414 104219277765839642) (.w4 189121263619347230 34165835719185253 103799668191333341 162060259485356358))) (.seq (.seq (.w4 78184530428105134 172338283659593082 49049581035131678 125472592776070510) (.w4 171214797571690782 166145679580763391 165723454230797491 26532171449178110)) (.seq (.w4 79308725192167758 88845306023709170 69174543708000890 221317558148205122) (.seq (.w4 183735834139758934 157136453087467610 104218843937703374 261983966457959210) (.w4 43284459394369038 157556646858785530 162060259485356730 78184530428105134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172338283659593082 49049581035131678 125472592776070510 43425158145052958) (.w4 157277310803317506 221345857765839146 215965152712658169 123922397426030618)) (.seq (.w4 98729231588591330 88878423438070394 63122917532963158 2604474824592594) (.w4 26810618439338974 157556646858785998 189085963158226446 155586618406014378))) (.seq (.seq (.w4 172338318124450698 171353147113411330 154604930681340754 199925597523612018) (.w4 84092743147131306 78181167328201202 167834658262418810 107737599053860334)) (.seq (.w4 29949582294322054 191762453634155429 32863369650019263 27380264070485518) (.w4 121252465283498846 154604836241480638 36806012301545834 50038904132705558)))) (.seq (.seq (.seq (.w4 203158079970936790 33706639233849414 121252508233437898 159111725900567294) (.w4 74803467607672382 167834658261632354 107737599053860334 42291961036445767)) (.seq (.w4 115196728931324934 10488196491318794 99712589997869838 228065102079131654) (.w4 158123385213617202 54542599478254938 250588245563212554 58342361250470374))) (.seq (.seq (.w4 32020928986549318 154604930698380310 199925597523612010 49048730579964330) (.w4 125472592776070510 164314305545441566 29914397922364294 240456207436907407)) (.seq (.w4 62981608844101306 118856363048633998 21465716209681038 188095655429472834) (.seq (.w4 37650789502753714 27803005019692126 171070130197959178 250447091578902306) (.w4 52285886185151766 74803497672312178 167834658261632354 107737599053860334)))))) (.seq (.seq (.seq (.seq (.w4 169945707684893246 155592975165756690 154601108208028550 49931333571907958) (.w4 99575030802748653 255512430009982118 123219049072761798 155027065786405634)) (.seq (.w4 49048610516179918 125472592776070510 29910004166103326 155592975165756690) (.w4 154601108208028550 49931333571907958 69173774792985905 25828368007891798))) (.seq (.seq (.w4 25404428784966838 37648431333834758 121668647483284158 56229482291729150) (.w4 48486347559077234 125472592776070494 164314305545441566 170082137321048998)) (.seq (.w4 251716860037894878 32022518193918278 154323447164113194 43565563929658762) (.w4 108722804304713742 229192612639871662 71849526547777110 258608736212550366)))) (.seq (.seq (.seq (.w4 42996099445228458 25403209001271950 38350967724507154 240875366008685618) (.w4 54536865537792726 159249693052702126 49893220061483782 189789693673411306)) (.seq (.w4 155308566726378294 154323455703974798 250445425133687082 159109831830735678) (.w4 49048777823290830 49189257639036270 154181747612914414 251712165562223386))) (.seq (.seq (.w4 37934436457087826 33709881899155846 208365551842956622 48344807110286286) (.w4 154181747612914414 29910455197567770 49931479484403094 176244424479414625)) (.seq (.w4 20340082608899770 159111373660160614 170504959689295774 99998690729988770) (.seq (.w4 258749245144534006 182328566674691450 102534907687934226 122373056500142510) (.w4 84095504939031502 49330875568424306 49931745901348214 0))))))))
def a19 : List (Nat × Nat) := [(1835,277702482866648264234361067210340618010643),(1247,12369371983393248690182855690271880210296812919355477654047826002255626252),(520,174245675893482583833312065270367220244486),(1179,1094410632253913831728760438842),(242,9736153364861895356906239530623072),(1343,328071251861326330741966890287080302444563),(1836,1173639399231232109419301126234),(1109,410092794929994398015873932999643938624663795532406798),(212,72846451331149568166592531),(1775,2596462903820493564872638899421203),(227,71030369223969923710320659),(354,2620600285734439661877541033162688335238660115)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99998690729985417 49927601333537782 249458935474752817 266072019344097930) (.w4 190629346762756914 102951970310654930 208365564622476622 159111725900565286)) (.seq (.w4 49048777820931426 125472592776070510 164314305545441566 32018691515812742) (.w4 197917950307799358 103231843312539922 84095504939031502 49330875568424306))) (.seq (.seq (.w4 125472592776070518 159247755964649758 168253589434177019 27099570840731706) (.w4 159107508124060750 170504959689295310 99998690729988770 250445648380760834)) (.seq (.w4 115616506188961067 27093105928670290 168254762032890870 49048610420364730) (.w4 125472592776070510 107736349167915294 61293767330733006 218216819490358982)))) (.seq (.seq (.seq (.w4 99577513338539098 6692007929911470 87469377657832502 157279290789925246) (.w4 101265341037613358 88033895322688790 59885276661614262 103798916377412994)) (.seq (.w4 171212422506548138 172197649296724774 182330387740824354 32019301344286994) (.w4 49049581169214290 250445648380757358 159109831735054846 170504968279492782))) (.seq (.seq (.w4 99998690729988770 176241864677462790 212162461738796730 99577513241149442) (.w4 250164405335955630 109569926562778186 248901139601232410 154745668127626538)) (.seq (.w4 156997386426323234 52291972238871334 48907774077896606 29914397921184758) (.seq (.w4 49896187852948366 199922462115173122 49189257639039402 154181747612914414) (.w4 248935288875977498 1760320288921129 110975038063971298 159108448753749422)))))) (.seq (.seq (.seq (.seq (.w4 179512244896306555 157556646858785846 154604930741371650 250164404373393734) (.w4 35682517604961354 154604840536446330 155590033117221230 1760049912649083)) (.seq (.w4 159107490932919266 21464281696607175 105767317250577274 179517179749927862) (.w4 33706639233843390 157279290780619134 48485909521174826 49470741188642142))) (.seq (.seq (.w4 154181747612914414 261983957852293914 255514649314952182 110693292325798686) (.w4 248900151821928102 103798628712650234 155304795533024242 172479016967931274)) (.seq (.w4 183736314179196238 37934231390718942 27096774755680266 123782376990642874) (.w4 191900790384565434 29907693427036486 250447078696360946 48907774048279830)))) (.seq (.seq (.seq (.w4 154181747612914414 251747349934312218 37929876257702953 85498035027381450) (.w4 169237858488748406 121252508319683266 251712208564591894 3702342487969186)) (.seq (.w4 2604483202194830 63826377361263818 122514584400628546 175289673498690850) (.w4 261565847031585254 89584267042688418 167834658262156658 107737599053860334))) (.seq (.seq (.w4 171032073698085806 49049581128849594 48344806935954798 34136487249154622) (.w4 59327648287888162 45529962723872154 84095504939031502 167834658262156658)) (.seq (.w4 107737599053860334 251431260669975538 250588447501387042 29910463878071054) (.seq (.w4 49049898910553650 125472592776070510 251712285814100254 70929254351699) (.w4 118853004358385922 70722703401880774 121956449016023006 159111725811831094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154181747612914414 251712208511896346 168223899319341374 229583163641759510) (.w4 37085150670298510 261986212667394998 2043924487311678 155027065980256430)) (.seq (.w4 918265180291898 32299358863426342 2041546144028162 123500665856919926) (.w4 33285294463587002 492604862693498 6403764032700418 168252223554128834))) (.seq (.seq (.w4 156856648940066234 159111725900566894 48907774083007950 154181747612914414) (.w4 105204440184326938 171208067409711422 45953949122761506 88419266817753962)) (.seq (.w4 172479046930729338 44403696636627858 168680887179739250 106893878357197574) (.w4 30756275870829778 154604930663781818 84092245116656590 107736039882820082)))) (.seq (.seq (.seq (.w4 155592975023803270 172338279479182162 159109831735054846 170504968279492782) (.w4 99998690729988770 115581602062209798 2042495367710462 258042371830254350)) (.seq (.w4 157556646858784958 110975269839114938 155027065886410018 49048610505429290) (.w4 125472592776070510 155588581267411230 18265914102190890 103231598615923961))) (.seq (.seq (.w4 352047737543458 168673942217622462 110834553906072106 154745668188179882) (.w4 49049898906358070 171211902770939246 159109831735054846 171349393209624750)) (.seq (.w4 242983830083011862 30752054030830470 125472592776072110 21364595500060958) (.seq (.w4 172194127541766457 119240055139144110 6686879907906102 162903653617568110) (.w4 93804390025988598 168676038094557566 110834553818384938 87468566024228266)))))) (.seq (.seq (.seq (.seq (.w4 18233345239090454 250447078696354666 84093533606841150 48907774081567090) (.w4 105063702748793846 155590033107651502 159249413888344914 49330875671057970)) (.seq (.w4 125472592776070518 242988502861287710 88599302031051123 88632613875684126) (.w4 63832540542474621 33706639202388438 124065243528630654 251430127959477474))) (.seq (.seq (.w4 94513218656211318 107736039882820082 155592975023803270 159249413888344914) (.w4 49330875671057970 85083708167751030 125472592776076026 265117295496859934)) (.seq (.w4 67203797862385713 165864342043036446 70868525986678322 124626844922480874) (.seq (.w4 99998707836060954 100278671036584306 73784328781760122 100136773861967434) (.w4 55807475910904002 70865107325356642 124061494082341098 54543866390977670))))) (.seq (.seq (.seq (.w4 85078871929330874 171352751988609534 157138128291566378 74384618242513870) (.w4 49049434993919550 48485720497390958 49189257639036254 154181747612914414)) (.seq (.w4 105204560438430490 243019370842758130 162342503222806849 208367072155996674) (.w4 49049581082975182 48344806935954798 154181747612914414 105206287020264218))) (.seq (.seq (.w4 242984663095251262 1906464121265138 106890124555780870 115478203778925494) (.w4 88599057228957306 123783768702912890 85081036545133994 155592708680254730)) (.seq (.w4 157281824884065106 261990477561270570 89581977729308210 49330875568424306) (.seq (.w4 125472592776070518 107737672017842462 87335412493290374 122941650061166886) (.w4 49049941898238926 49470741211841902 244286596549773486 0))))))))
def a20 : List (Nat × Nat) := [(1354,326708294705148372629452231909298887983123),(1624,2256045972109435430432201558985654438518540120338829934611),(1295,2676323562020816769675828238395356786662432787),(1777,4868288383326006668695896152342547),(1582,64306292938709613472948298034868961376),(1195,120901474197436084119543948),(752,5760630225964008635370848028696595),(606,149916247450676473257009325),(50,79763131983868702480787531657284567136),(629,18300323175131405426864),(628,114900550761149698376541982416071949812737309244063635355194267520142288887827),(1788,1058434981397004307),(1735,19435347690691925738719746042340973143377411169828448101466131)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251714016820268021 171071350059897614 48344806935958078 154181747612914414) (.w4 255619397217225498 121951230612408754 250447293442887054 48907774088910386)) (.seq (.w4 78181184508594538 164455042986476922 170509826001411058 99998690729988770) (.w4 29626226070622634 168960210345073970 97603991896429254 196400958176299902))) (.seq (.seq (.w4 351863078715550 169097120935248738 234687237299835598 157138196899237238) (.w4 49049581168036646 251712165562221934 162345642961734510 48486347666559742)) (.seq (.w4 125472592776070494 161641860929753374 30892808718948879 106467912114307122) (.w4 110414420103594562 157138196929125102 74809553626532646 84093383084016994)))) (.seq (.seq (.seq (.w4 161640186028950326 97463612022263090 48907774088907046 87330899555190782) (.w4 125472592776075042 122094626701906206 248373644577676274 235281076652808733)) (.seq (.w4 17945337624199689 36099782099403962 20234215993708854 115054823089047597) (.w4 261990413097566782 246502593565493314 118856006669765522 82404773785438778))) (.seq (.seq (.w4 71988717840566950 208364516637613006 154181747612914414 251712723955813146) (.w4 73648470544027966 183172957200385794 242568953199658618 6404348165423634)) (.seq (.w4 234265218031616010 121811047207731846 106468762723091762 165721203705190942) (.seq (.w4 246504612131703714 155025523937451298 74385863840829754 48907774088907250) (.w4 102388032505710954 161640147241341502 250444875331995646 234684501442628018)))))) (.seq (.seq (.seq (.seq (.w4 167834658410666994 159106782303555054 37648633225972147 27803030721725282) (.w4 100420993418726270 83359155191749582 177438497203489494 121672972533308117)) (.seq (.w4 170086440927168946 234684501553122702 102954422832927218 159111373674058494) (.w4 74803467607673174 167834658261632354 107737599053860334 108550147901297214))) (.seq (.seq (.w4 113647259162052230 13723724246751738 232576166365301526 169802818392100042) (.w4 177965927727827798 103233398139460154 6545300382489130 211125573320774)) (.seq (.w4 154746930828215362 250445425131327798 50879486169254718 107736039882819178) (.w4 199922462115173122 170504968279492782 99998690729988770 122798807997289222)))) (.seq (.seq (.seq (.w4 261989953516147114 6092959938580878 235668074829512766 37507693845610906) (.w4 154745668084635634 122801453815632182 14465632491998618 89727615685563129)) (.seq (.w4 115200916401756918 94507493379080602 102387998144923298 261983962027856446) (.w4 157701172655100302 165583717440621982 84797263992394362 223566518967797122))) (.seq (.seq (.w4 103798684620362426 96760152271950198 250446112249289030 159249413962796022) (.w4 49189257639040562 122515731135533830 89585770271670774 167834658262156658)) (.seq (.w4 159106782303555054 175290206289171319 122937943504394566 49049941785910222) (.seq (.w4 49470741211841902 162066899543329782 78184530428105134 167834658262418810) (.w4 171350943790468590 98308959374120738 238201971281464018 259140170899590582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94509048199191530 159109831735054846 171349393209624750 88596196784411510) (.w4 238203346660038158 49049748672943906 125472592776070510 95040663137882398)) (.seq (.w4 86942780388219206 86909223961953509 49049941945292302 172338309483922798) (.w4 199922462115175394 49189257639039402 154181747612914414 251715356782168858))) (.seq (.seq (.w4 59041298410675179 258049845073873678 49048610505428066 125472592776070510) (.w4 172617817358405918 33706639204750110 171210927870120318 157277311009888034)) (.seq (.w4 3695706760220970 99575056516317574 54538227068376166 116180143202961018) (.w4 250445571082880446 49048730579967254 159249413829231982 49330875671057970)))) (.seq (.seq (.seq (.w4 125472592776070518 125331962596233502 37936426187031318 157556646858784886) (.w4 208367076452930234 154604930680953842 116147356566229318 44128661043871806)) (.seq (.w4 33706639204748386 171210927870120318 157277311009888034 119944872141721898) (.w4 67202754201323510 117450645982085514 37510361192143410 104358426027951430))) (.seq (.seq (.w4 93522919421053834 80292899847603762 44124262817924622 37929189082992030) (.w4 33707648516161538 36944439106408830 157277968021654970 250447078694392110)) (.seq (.w4 94506939339316502 48485673249211762 103797185554875742 162066882305790722) (.seq (.w4 78184530428105134 167834658262418810 171350943790468590 175293290067334946) (.w4 62981590529973226 116045233984571022 6686609337818078 157556646858785846)))))) (.seq (.seq (.seq (.seq (.w4 123500949329089210 154604930682260158 49048610516179918 125472592776070510) (.w4 107737672017842462 171212409637505926 251432872473466658 115587838177512318)) (.seq (.w4 62987484483485758 107030870865936574 168678688251118526 157277946545376338) (.w4 171214836229935402 251432872473466658 107742190279395326 101402499841497626))) (.seq (.seq (.w4 105912620268589414 159111373582177722 170504959689295310 99998690729988770) (.w4 62987702401598230 156712332758059798 27803649044585694 157556646858785846)) (.seq (.w4 155590011544867514 37370585838165215 61721323690331062 93523211604923706) (.seq (.w4 50457273704187866 195696325968335482 37928957366699454 168678688041140234) (.w4 155590011544865670 235104875644918982 49049941812381694 171352837961352558))))) (.seq (.seq (.seq (.w4 250447220332894534 170504968279492782 199922307462271650 251435204588933546) (.w4 61686140491600758 107456188450801406 111401601378360286 6686609279622366)) (.seq (.w4 157556646858785846 261987552741495482 175293289929574130 166425256204901354) (.w4 71994400125162082 48907774088907766 227648116688362466 250448719375697370))) (.seq (.seq (.w4 170504968279492782 199922307462271650 259175766448476586 37789332036949435) (.w4 12877542626892766 6517044888149270 258042238771725514 115342049060651398)) (.seq (.w4 189787881197214942 154323455789829558 103801892889891114 175293289928397570) (.seq (.w4 71994400125160334 48907774088907766 227648116688362466 250448719375697370) (.w4 195732163067185326 0 0 0))))))))
def a21 : List (Nat × Nat) := [(1671,1228113596884500295305401999505),(143,30907147359950446912218813486904746003),(1717,2475556962546639203824337608995931609383567379),(1260,653384518133807184960458282657891756867603),(1480,1058455874466742291),(1245,8670699365957944737811),(1411,9482711927508234633235),(1692,1228109365422604021553852694547),(617,46590561112045306093542699383516741585090636824702),(1786,8892389078509199556627),(313,628944570326323233868015206419),(374,76775460244894911947866131),(1670,636372210562035530362159104019),(1841,581880785715765780614499008531),(1787,42540427812457265279600320766951956499),(1847,212357466898782823312044082649475714359315),(1390,35352769563002581476465968266641801927735740989459)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125472592799535853 99998841123180830 67735889738144754 22732465232218034) (.w4 90145717816066478 261987569919134810 170504959689295774 99998690729988770)) (.seq (.w4 104500873134540798 8127652463283255 184718200529423453 261983227596440618) (.w4 199922462115171170 49189257639039402 154181747612914414 27800402196106010))) (.seq (.seq (.w4 93804299868996651 244393880587011726 250445708563385566 48907774087596098) (.w4 154181747612914414 109743344437889818 90145636444474457 177823553905952226)) (.seq (.w4 251571114654372382 101263687475070938 57774291688561942 48767165405791602) (.w4 171352837886903654 159251415283992574 49189257639041998 154181747612914414)))) (.seq (.seq (.seq (.w4 251606496529684018 107456111107315885 251571660142222302 34410794826665006) (.w4 70383811887294 33707648547356682 52288695092056446 251432872473463686)) (.seq (.w4 166425256197163902 71994400125162082 48907774088907766 227648116688362466) (.w4 250448719375697370 170504968279492782 199922307462271650 47506583962063274))) (.seq (.seq (.w4 67875733873300922 119136253186213810 234258019687537282 90142556822503426) (.w4 110693799157373682 166427227657145782 104505494468363590 261987569993845394)) (.seq (.w4 48907774088906654 64811088754051614 171212169004647810 171352837961354082) (.seq (.w4 107736744375032818 208366711314651462 49189257639041998 154181747612914414) (.w4 91165759804610098 212445289570829817 90150249048378142 105205088712592018)))))) (.seq (.seq (.seq (.seq (.w4 353001262748886 157556011236787134 168674706609474786 229194768736523366) (.w4 54537514294773334 71994172488222330 154604857716311514 101268265859486066)) (.seq (.w4 79307170337856790 49049941765850534 48344806916818286 53270649069701482) (.w4 164455042985952618 172338279479577478 199922462115175394 49189257639039402))) (.seq (.seq (.w4 154181747612914414 251715356782168858 52749046883488070 125365742512573897) (.w4 125329712030354885 73818614480670187 218354400076431410 93522923691903862)) (.seq (.w4 244392115355454366 155027065843162358 48486811458013250 164314142327768414) (.w4 251430652069741594 124067897947528470 164453264870410602 95914795278601114)))) (.seq (.seq (.seq (.w4 227648116688362466 48202793920957898 168678688041140234 251712822598503850) (.w4 49189257639037942 170504959689296214 199922307462271650 52709241196581290)) (.seq (.w4 157277310969516802 175329075645321514 227648236847308017 7111033586124798) (.w4 84098292235701738 48907774088906958 107736057063213418 159249413963321922))) (.seq (.seq (.w4 49330875671057970 125472592776070518 208367080725877022 233695563658855899) (.w4 54537514292677394 103231839017305722 43002232660499082 211121289757862)) (.seq (.w4 264376525109657602 157982647631550718 122518806203269898 227645694266643130) (.seq (.w4 157277895108265982 100420993418596650 57775159427931086 107736039882820262) (.w4 102532485328997254 159109831735054846 170504968279492782 99998690729988770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52709391481246470 62981590627748782 37928957215447394 359448053483150) (.w4 169660070960372678 26958588593249518 250447078696358586 48907774048276906)) (.seq (.w4 154181747612914414 172622211113487130 103518781543879454 52707072149752750) (.w4 107739359887952594 170086441075512023 97465888445894062 154323455648667974))) (.seq (.seq (.w4 199925245249261866 49189257639039402 154181747612914414 251712165562223386) (.w4 208364980553191854 157701103886468570 217087608003924695 36102711485600642)) (.seq (.w4 117446608928706918 31737164866853510 32721592783274026 125186006630073550) (.w4 64111107855287238 26958588593244918 157277916522938710 52291619962294562)))) (.seq (.seq (.seq (.w4 48485720493852018 125472592776070494 103797185552650526 171212409637510130) (.w4 103515624777517922 157697238462827438 116993220305159642 260435896901376646)) (.seq (.w4 32722748312978310 115615857454941390 157563570377133522 154604930741371646) (.w4 103795373028476422 105204431591775218 52711001926865222 229196606956964562))) (.seq (.seq (.w4 100417961092646482 171352837778245242 250447220441946438 199919103345756334) (.w4 171215149760188842 49048610466235814 125472592776070510 107739725012209950)) (.seq (.w4 170086441075512023 97465888445894062 157701103946635590 154604840536443822) (.seq (.w4 159109831819989358 170504968279492782 99998690729988770 159252149719731190) (.w4 52712548183642882 258466061767315843 43002597790647102 37788017771087014)))))) (.seq (.seq (.seq (.seq (.w4 157982647694335322 223564676424598282 86910546666261914 233274584036739638) (.w4 156856648940064166 95915018761474418 103797185505068402 159249413824388082)) (.seq (.w4 49330875671057970 125472592776070518 208367080725877022 233312383880989606) (.w4 110975153866873633 110972946477386835 157556646858784958 154604930741371646))) (.seq (.seq (.w4 241684839678544766 189788263449298234 104083260397128786 227645694256810638) (.w4 157275489784760318 157138196928729378 95915087321570254 103797185505068402)) (.seq (.w4 162062346884291570 78184530428105134 167834658262418810 171350943790468590) (.w4 157699514748311330 52713308324303174 33707876152936719 2603701663367274)))) (.seq (.seq (.seq (.w4 116182080296911614 261987552741494202 91974599817007430 88597343503060198) (.w4 95915332294084986 103797185505068402 159249413888351218 49330875671057970)) (.seq (.w4 125472592776070518 208367080725877022 12001417668792706 171210927829222714) (.w4 40046593980468094 148834457478566058 146864068214722678 145456809293713598))) (.seq (.seq (.w4 144190210552041686 143205065312243962 141797703312412934 141093942946238734) (.w4 153900744959922450 174590027734650070 154044540653470598 172478647626174710)) (.seq (.w4 156997897517730658 104924584458260474 26955590586272638 42011138894271262) (.seq (.w4 71418895073290 157279290902119350 53797956261974314 100141206280537638) (.w4 99998712171922914 90182813584657902 0 0))))))))
def a22 : List (Nat × Nat) := [(57,703197094000076118892635987987),(890,9482495717892346871827),(374,1058434981195677715),(1120,9482684888866093269011),(1657,8670699351114537762835),(579,8670699383551540068371),(825,8892389078507387617299),(85,42207857142165936933801806152031535123),(244,58722723907809462130338898165436570587678856505144033615090972656453025811),(640,22499633956177120802577735713105212768200054031233645750181907)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90182805010713089 34450647825322133 189788263449303765 154604840536441810) (.w4 155588422419943790 46796651660610403 229196606950411106 104080447296838834)) (.seq (.w4 95210652570158674 12035252342164022 139404749396708582 137575114802139798) (.w4 135745463026782006 133352852708200190 131241725956394686 129834303826759306))) (.seq (.seq (.w4 54539756145282658 155589831085721210 157138136802073062 127582439586467406) (.w4 126315759240285730 154322493652143614 154463244063935986 261985925035658022)) (.seq (.w4 52286246958206598 95914361445615822 48485720493852018 48626290482546014) (.w4 103798916484369398 159249413888351218 49330875671057970 125472592776070518)))) (.seq (.seq (.seq (.w4 208367080725877022 97606779455768026 250446112296208022 107736039882819926) (.w4 162064477188987890 78184530428105134 167834658262418810 171350943790468590)) (.seq (.w4 51267365834397474 1760359018466114 359447995812622 33707717269717762) (.w4 34133649245933018 124205981047135418 250447078696357306 49049580983491862))) (.seq (.seq (.w4 251712165562221934 172338279479186218 159109831735054846 170504968279492782) (.w4 99998690729988770 164453363802510086 190599003980370246 115475528054412390)) (.seq (.w4 353001377694758 36944417621214142 123078711147561974 105206531823831766) (.seq (.w4 52291972149612918 167834658262156658 107737599053860334 52712548247604102) (.w4 172371973482156610 13725167313425705 261988179695045842 227645788762080718)))))) (.seq (.seq (.seq (.seq (.w4 27093575006881790 162062024683228606 251713857794675462 33706639233845926) (.w4 7110999267938686 49330875623215906 48907774077896054 154181747612914414)) (.seq (.w4 100001628518946354 103800256520589890 122375994355290486 249175776919718791) (.w4 27093575076877610 162062024683228606 251713857794675462 7110999224814246))) (.seq (.seq (.w4 49330875623215906 48907774077896054 154181747612914414 100001628518946354) (.w4 171248697814880834 54537518430887089 46658259267946106 95070825641610118)) (.seq (.w4 71994172489009810 164457014337277386 171352751979038170 100420993506940706) (.w4 74384618242513870 95914361472092502 48485720493852018 48626290482546014)))) (.seq (.seq (.seq (.w4 170504968279492782 99998690729988770 12742228492782582 106616131516956718) (.w4 242423439756822490 261986015088286462 190069265866360162 245801723683736978)) (.seq (.w4 170504976869689706 167832506581585390 54294341779785194 186272742376932357) (.w4 33706639233844238 169241986000296458 2744400353335819 154325182429201474))) (.seq (.seq (.w4 103520417860489510 99856986914755266 168396135229490590 54678250665775530) (.w4 115201101192693750 100417742037260222 60870727041747774 165158730427991410)) (.seq (.w4 190349959291015774 121250485260327886 49612552412666698 125472592776070526) (.seq (.w4 159109831679873310 103235945127123755 230179205368060118 77338503301766418) (.w4 103514800020458110 190349959291015874 71427485942488014 54257589648561230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88039294142188962 122235750689736050 53276640615797426 170504976869689706) (.w4 99998690729988770 206640178584163890 244675638995125646 122941353713407934)) (.seq (.w4 101263833449826286 49048872323456278 190071018268329326 245801723683736978) (.w4 170504976869689706 167832506581585390 54258040716199402 106576674767048098))) (.seq (.seq (.w4 46239422720317374 249778713033252118 36670102409124409 249742424768584294) (.w4 115197265625678082 70863483672533818 122515194327796566 190071787120952838)) (.seq (.w4 169240560086225682 168397148765491906 154604930697203106 48907774087601430) (.w4 107736048473016494 49612552412666698 125472592776070526 159109831679873310)))) (.seq (.seq (.seq (.w4 22869844179193251 118853004348948738 70722703410269382 190073616849636306) (.w4 261987552741494138 104220858258490722 110411847525796586 53276640617238846)) (.seq (.w4 170504976869689706 99998690729988770 178073809932588594 214979629568693414) (.w4 106475509892974358 266345703157334202 30329751392551838 250448062193271838))) (.seq (.seq (.w4 74381671952747326 48907774056270462 107736022702426190 155307187829017994) (.w4 49612552412666698 125472592776070526 159109831679873310 241865024323161506)) (.seq (.w4 74805117020738958 48767826830230882 49189257639036262 49470741211847498) (.seq (.w4 154181747612914414 250763759559707418 9078265931175549 115056523836326250) (.w4 106470068226432166 121391884292922110 110414261226642390 48344807110283630)))))) (.seq (.seq (.seq (.seq (.w4 155307540080823186 84795962608127394 167834658262680962 199920653926600174) (.w4 44654670923895210 232007083155588234 71849595323876442 63830942880566106)) (.seq (.w4 105063659790471474 3876906100758431 206116122633769314 228213965841694722) (.w4 45957281890238538 37085253772188630 58337851665747322 261990477611472062))) (.seq (.seq (.w4 103513915232159810 122798198200011498 49612552412666698 125472592776070526) (.w4 159109831679873310 35542307321121782 115053190937641818 102107206254795130)) (.seq (.w4 107742542561612150 110412186828214598 84795962608128318 167834658262680962) (.w4 199920653926600174 215223099503481258 255615548845393550 171634609133652398)))) (.seq (.seq (.seq (.w4 101407683863742462 4298414010733038 6831860596804490 77616804525178930) (.w4 29062585583733714 261987552741493826 48626290477958498 104219269148117058)) (.seq (.w4 121386906282560234 121954735342689378 49189257639037942 250443853075122854) (.w4 84795962608128318 167834658262680962 199920653926600174 220430386529898922))) (.seq (.seq (.w4 115057842387096306 229194248988203266 58337851639793710 71995027282657554) (.w4 250445360736963982 56226896732162878 95914361445615002 48486347559077234)) (.seq (.w4 48626290502731102 102388023915514030 122798198200011766 49612552412666698) (.seq (.w4 125472592776070526 159109831679873310 99577659369753323 38070278949640250) (.w4 495624217887702 32870331811561478 26143064450466718 0))))))))
def a23 : List (Nat × Nat) := [(640,335270672383563530483510132324709365179208894837350419),(378,129203488161811),(385,9335137957872771792915),(1666,39214822338558536512812800860429344787),(872,5977303579567103148051),(1781,5132046387552495619238151804526611),(1511,22498702075415591484057667995513560040172465095793747708936211),(252,135409100721789685124554897),(1816,46590739803844082612963369788419501032946650988670),(698,8892060294843868643347),(185,3337839310318796443770380694414333297454759097707774263137669037395858321976558856651215646908432)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252981925321835237 102950398537566370 77899795618271930 103515710528357746) (.w4 121668681860186902 110409446769494762 84795962608128318 167834658262680962)) (.seq (.w4 199920653926600174 61404601010688426 251008821710227198 62562999888321758) (.w4 121952321502905714 98308848649700642 165441957808643350 155311689040729370))) (.seq (.seq (.w4 49612552591969698 154181747615401342 199919228010171162 37936055872098730) (.w4 35254747275788474 168820409068880586 98025840448838878 156997386425667958)) (.seq (.w4 107736039882819314 121668969693516102 257905151997446890 84801838008832318) (.w4 125472674267727234 53274261184123166 179618400431314482 12878577550563558)))) (.seq (.seq (.seq (.w4 70722703277100338 224305111708930338 258049815050261777 243126190928888198) (.w4 110416430255380710 156997386425667958 121953781846580502 98308848658481942)) (.seq (.w4 53276640617238846 170504976869689706 99998690729988770 118825496293479986) (.w4 250445480843353154 48907774051949846 107736048473016494 48626290502735246))) (.seq (.seq (.w4 245799498779002958 49470741211842026 154181747612914414 71464315359136538) (.w4 73441834507725 9225256926904658 157274536274760702 107736576802361642)) (.seq (.w4 168681874909758230 210193618788226766 48907774076584798 48626290502735246) (.seq (.w4 105062010423674958 46240135548177278 122798198177992066 49612552412666698) (.w4 125472592776070526 159109831679873310 62981553110419759 121811287841610011)))))) (.seq (.seq (.seq (.seq (.w4 241864273710745902 205407290032330126 49048730589530990 48344806935954798) (.w4 78181158738004050 98308294610453882 257903610160416378 122798198200011766)) (.seq (.w4 49612552412666698 125472592776070526 159109831679873310 50038376994740559) (.w4 180495831070344238 22877407631446750 55664874333211954 165297844447943670))) (.seq (.seq (.w4 171775905063178838 70868281199497998 36810723825878650 250447070057792802) (.w4 48907774051949846 107736048473016494 121668407052800326 53276640647514858)) (.seq (.w4 170504976869689706 99998690729988770 46271196803962418 9360033006950633) (.w4 206113678819787754 103374882885278406 87610536273185430 102955741271104542)))) (.seq (.seq (.seq (.w4 261985924946399606 48907774088907206 71990225441722694 46235990898973646) (.w4 245801770916187530 49470741211842026 154181747612914414 107739402982722330)) (.seq (.w4 179651418927961807 6826161208229946 69320538188877106 190073397801322458) (.w4 205410068823741202 49330875766866746 96760023392257398 155307540032327054))) (.seq (.seq (.w4 84795962608127394 167834658262680962 199920653926600174 157521321926529450) (.w4 33432001920434442 95349650605804070 87613843323159598 36949859242283958)) (.seq (.w4 121393812532040378 243127475119397446 58337851642808366 71990178110835778) (.seq (.w4 121668406982282638 155308566600026858 250447078696357282 88033569100467006) (.w4 74944205096028838 107737671969998186 49612552412666698 125472592776070526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159109831679873310 63123802409176483 262686721838486754 32584467323355142) (.w4 29208404218020762 101265353922255674 49048872323456278 122236309090272622)) (.seq (.w4 84801838007390898 125472674267727234 53274261184123166 122794848160126514) (.w4 71712822091481919 50602026981723338 56226535954909990 74803467607672426))) (.seq (.seq (.w4 58338195081725282 190355095945677814 245801723683736978 170504976869689706) (.w4 53273844596019874 32620768573066010 191757866669639213 70491180957794)) (.seq (.w4 169385562561905002 106611707635765954 173323844635169194 61998378149319474) (.w4 72976019280304570 64111554553513974 62565808749873958 49048872318994930)))) (.seq (.seq (.seq (.w4 165441957806146926 250448169548059930 245801723683736978 49470741211842026) (.w4 154181747612914414 12776782714964762 61997112102687909 101268639535400706)) (.seq (.w4 56226896546438422 102388015325316802 12744140931404374 29204809274951182) (.w4 107737727873653710 121250485260326170 49470741211847498 48488920385127914))) (.seq (.seq (.w4 125472592776070494 118958751893754142 70581961493911994 121250485246827798) (.w4 49612552412666698 125472592776070526 159109831679873310 3451107205877047)) (.seq (.w4 13729531043318646 32581117348089242 100277240767909174 261990477510148926) (.seq (.w4 107736039882819134 190352609266568610 245801723683736978 170504976869689706) (.w4 53273844596019874 169417607254444826 115194293497828341 235245806368656342)))))) (.seq (.seq (.seq (.seq (.w4 104218770950130146 107736039882820082 245240873966309970 245801723683736978) (.w4 49470741211842026 154181747612914414 115233674237643546 36663118627017913)) (.seq (.w4 122513420524786574 154604930812677322 155448303343836438 82125489310864054) (.w4 168396135229494562 84795962608127350 167834658262680962 199920653926600174))) (.seq (.seq (.w4 169276869737647526 168993719656712677 122513420292660497 173319761049621186) (.w4 54542427587416882 169381319047186042 190071787120824918 250446060799462802)) (.seq (.w4 49048777859341590 53276640603211118 170504976869689706 99998690729988770) (.w4 168431336696387122 70714521486297 41453480330468754 26952601285624814)))) (.seq (.seq (.seq (.w4 121387215670281054 84795962608131350 167834658262680962 199920653926600174) (.w4 168393287577571754 4687384613553422 117732529074930466 70375208059026)) (.seq (.w4 121814036401291450 51583302494391054 50597470194178138 154884653269321494) (.w4 261985899176988974 57774334595237218 122796746433037682 184861197245156206))) (.seq (.seq (.w4 49330875682722578 110416421785634166 53276640659706174 170504976869689706) (.w4 99998690729988770 154919970878592562 183173352289015537 26393431026506934)) (.seq (.w4 70383800222402 27944004274028738 154323382692287802 62565808749875566) (.seq (.w4 48907774056269210 49612552591969270 154181747615401342 122798597545333054) (.w4 100001847591111534 154922891357786786 0 0))))))))
def a24 : List (Nat × Nat) := [(1593,42040892326520676446676697033080021011),(1606,615301641447689131634910564448547359662225),(872,729651315864764435),(231,3813494145514931050592598688530451),(1310,18300255614538045849743),(845,467990302138417801415497089043),(1200,1228113596884500295307079844033),(1196,729636471048503315),(1830,7600788211333467471891),(1100,596748760129801349838550597651)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61401457128444209 106470948737320702 249462938548505430 121668407177190310) (.w4 155027065842766130 107736039882819314 49470741211847498 155308523653632750)) (.seq (.w4 102953220133294770 257625772941840982 199919228010171162 64108645888004522) (.w4 165019981625365626 190458283654976086 247910354901075190 71707943008541670))) (.seq (.seq (.w4 107742542650870618 49612552412666698 125472592776070526 159109831679873310) (.w4 105065674130526526 257623114317366542 264096978731965319 115055935419910102)) (.seq (.w4 37372810400957486 13722993923136622 172899253700592414 247910823145047454) (.w4 82125373243721230 171775905063178686 45536439516467982 89587406653033254)))) (.seq (.seq (.seq (.w4 78181167328200298 245801311255856506 49470741211842026 154181747612914414) (.w4 122798314236742426 252238154157330750 69036769829655318 59041324333209330)) (.seq (.w4 99571835387579590 121386906424777778 62565808749876622 49049851574421570) (.w4 48344806935954798 104921281525516370 110416202576104866 245799412948208338))) (.seq (.seq (.w4 49470741211842026 154181747612914414 155308674046823194 17909669053534898) (.w4 115053457242652930 92255349909818674 95074459074628514 82404460390192262)) (.seq (.w4 26956466892641562 155167811915287250 49049941795478806 49189257639036270) (.w4 45532303434124706 155307187902290894 84795962608128690 167834658262680962))))) (.seq (.seq (.seq (.seq (.w4 199920653926600174 132367633400697258 133489840688795290 134478778384453350) (.w4 136730629739581186 138560260039970618 137576008155467614 136590003921424254)) (.seq (.w4 135745621940178846 134338285710282694 133353157650354158 132227296397299718) (.w4 131242181222404142 130679265628065882 129834866466951282 128990484485836946))) (.seq (.seq (.w4 128146089619689654 144611671399534798 174167604825624774 171070954809398038) (.w4 62984005518692942 140952105865250446 2043367339396050 253965159369216338)) (.seq (.w4 77761918576952346 154746793467122114 127300951751594350 126034275673247258) (.w4 125612917905886714 101265336715776658 152775863068859670 62562531717353846)))) (.seq (.seq (.seq (.w4 86767038905517762 74803467607673286 48767826830230882 155588495371339110) (.w4 122091968154633014 110411847645463822 121668407053583350 53276640647516470)) (.seq (.w4 170504976869689706 99998690729988770 77797785764959794 239751502039554773) (.w4 47079062920169766 103520065724026242 245799412948209058 49470741211842026))) (.seq (.seq (.w4 154181747612914414 155308674046823194 173461859013989042 48907774088911874) (.w4 154181747612914414 24706375477201690 254666145248255042 236656011689925634)) (.seq (.w4 48907774086153790 74944187915634766 49330875568162154 71990972750431606) (.seq (.w4 53276640545279374 170504976869689706 99998690729988770 168397144461743666) (.w4 107742190374684282 172897668947281419 171634609233925254 57775472807314954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49330875568424306 245799412948206966 49470741211842026 154181747612914414) (.w4 155308674046823194 250447091489116850 104786195185765366 206110053940140282)) (.seq (.w4 224131401645494610 154604930596275646 28926302043703974 47077538153303438) (.w4 48767827005607330 36946264467506534 168397144426876282 49470741211847498))) (.seq (.seq (.w4 97462336479368754 170504959689296326 99998690729988770 220430940710308670) (.w4 13726851011775246 226101769496238338 121386932069664726 62565808749876622)) (.seq (.w4 49048777823290942 48344806935954798 78181158738004050 71990384288007546) (.w4 155024123729743246 121668995450084302 245803162485590738 49470741211842026)))) (.seq (.seq (.seq (.w4 154181747612914414 122798314236742426 170086441075511607 155025485268720286) (.w4 122092745526412602 122798597663032590 53276640736119678 170504976869689706)) (.seq (.w4 99998690729988770 192285753635837490 100423780878195058 50879168527403838) (.w4 59324010335765874 241860661628312526 48626290502735246 245799498779002958))) (.seq (.seq (.w4 49470741211842026 49330875671057970 125472592776070518 88985025538494750) (.w4 3733054671620486 2603697469593982 173884312998448082 225818550846034762)) (.seq (.w4 37088075702143866 89581977825119610 48767826830755186 49189257639036262) (.seq (.w4 104223753076673910 107737706397633278 84795962608127042 167834658262680962) (.w4 199920653926600174 79734552962109866 171772602132403334 81983311851655950)))))) (.seq (.seq (.seq (.seq (.w4 121529254408164162 107736173210045310 84795837871098030 49049580980864386) (.w4 125472592776070510 250447216175026462 99576979747080986 247493790482631046)) (.seq (.w4 248615236409432338 79733712285930306 49049580981782078 48344806935954798) (.w4 78181158738004050 250444170902832506 245801182474210046 49470741211842026))) (.seq (.seq (.w4 154181747612914414 107739402982722330 77202262730507675 122800350047439730) (.w4 48907774077898106 121246847355127982 121529842937562774 50458111264885630)) (.seq (.w4 49612552412666698 125472592776070526 159109831679873310 71846498776812963) (.w4 249458935430318938 172902771264655902 81841184019125382 122798696462619930)))) (.seq (.seq (.seq (.w4 84092124658731814 48907774053386738 121246847355127982 99012003714500246) (.w4 121952321553763710 84795962608125338 167834658262680962 199920653926600174)) (.seq (.w4 20199339755409834 72833331742316326 118858484895648226 165019745450530650) (.w4 162062368392024634 184579760959591166 261985924895939478 89580964020029782))) (.seq (.seq (.w4 49049701250565738 104223753076671854 121950414589726114 194154746312852890) (.w4 78181150147807310 121529842750129530 236653786884148094 245799507369199698)) (.seq (.w4 49470741211842026 199920653939315438 45286992131854762 70582098878203441) (.seq (.w4 266211966570399490 247490019435544650 225818263052031422 261983966339468154) (.w4 49049580987156546 59324551551452526 103516131481820110 100314392277617654))))))))
def a25 : List (Nat × Nat) := [(1228,18300255614538045989007),(1792,42540468498610615069029772103774756883),(735,89066951671827),(566,44033089637769471445375849931276523252942533550226),(358,9335137957872503357459),(872,8892060312434376966163),(712,2856861298062343924872309766144036345954179339347327975443)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 194154746180865401 74803459017476178 53276640547898722 199919111935953258) (.seq (.w4 49189257639039402 154181747612914414 254531518453615386 122091968100375554) (.w4 236656011689921314 49049851570101198 48344806935954798 78181158738004050))) (.seq (.w4 121529842750129530 84795962608126846 167834658262680962 199920653926600174) (.seq (.w4 122794998436139434 184861128520271259 50459627447978110 49330875615088034) (.w4 103516131444852086 49612552412666698 125472592776070526 159109831679873310)))) (.seq (.seq (.w4 92502737038019574 93803784501790710 77481027637675434 184579752315524442) (.seq (.w4 84093533432122150 48907774086154406 27099609457953630 45816896587894138) (.w4 103516131481295582 48486347694349018 49189257639036254 48626290502736454))) (.seq (.w4 99012536160030090 84795962608127350 167834658262680962 199920653926600174) (.seq (.w4 77941379358724522 103937265876539109 212305346697431622 228492189431435786) (.w4 224267565054892306 74387757775258902 49049851598539390 121675201632732526))))) (.seq (.seq (.seq (.w4 242001815739108094 121530109105867502 74807900193491838 49330875567900002) (.seq (.w4 74949934649640310 53276640548160874 170504976869689706 159109831679873698) (.w4 236763026199350766 242001837178161434 107737474589461898 74949934633127294))) (.seq (.w4 36946264355702122 84801838007782778 159109831632815490 49049701286086122) (.seq (.w4 125472592776070510 261985924895543582 72978063568968263 64952319112742902) (.w4 155164822584231754 159109831819987750 48907774053386142 170504976869689138)))) (.seq (.seq (.w4 99998690729988770 21466020080880466 113508995629387586 134197367719923514) (.seq (.w4 135604716946657058 101966365580922630 61433797079143590 134337057293144378) (.w4 132226922735668954 130678754527219358 128989857421004402 162626069891714630))) (.seq (.w4 127019468157423918 125893529594695182 167270338312343030 130819474857332226) (.seq (.w4 136871371523035434 184579443046944574 84093808353937046 48344806935958270) (.w4 104922445608716698 99012536170120182 49612552591969478 53273994989208958)))))) (.seq (.seq (.seq (.seq (.w4 49048923861486582 154181747615401326 250450355704236826 22876843900113570) (.seq (.w4 261985950636510514 245801723671809014 49470741211842026 154181747612914414) (.w4 69071778057095962 60031498981280921 121809870324828946 73678332251408690))) (.seq (.w4 184582891873568758 256355441777903322 92958706708319146 103516131444853598) (.seq (.w4 27093094094412750 62986333279028034 62559671247637458 86768172950817598) (.w4 35680155241743730 84801838007782774 167834658262680962 199920653926600174)))) (.seq (.seq (.w4 168713919676091134 168677605754344369 139687074775895910 142219550703816590) (.seq (.w4 144330681750982618 147286254908018714 149256639876763750 151367775218765990) (.w4 162345303599943754 171070954809398038 115054818920829518 156007568218066854))) (.seq (.w4 29351370798205710 152074078253155318 36944417556074706 121390965072796378) (.seq (.w4 250447156005508494 174308037464099646 84092558551748854 88033946883655362) (.w4 48486347559077234 48626290502731102 107736048473016494 155588452438445970))))) (.seq (.seq (.seq (.w4 110411581237562742 49612552412666698 125472592776070526 159109831679873310) (.seq (.w4 22869844193874247 118853227681349890 69316462389693638 220891213952911322) (.w4 121956560681769726 94513218745471342 107736039882819926 121670717744811382))) (.seq (.w4 184861832952220414 49612552522896146 49189257639036286 165160147838505710) (.seq (.w4 99998733739823706 159109831636357794 73114759483527771 56934243433646406) (.w4 191619092036916526 100419245292193182 81876531470075542 106468767024749489)))) (.seq (.seq (.w4 105061920354535702 52291972099939278 88033062121048406 48486463523194226) (.seq (.w4 121530521409488222 245801045035387774 171634609229073262 78181184508594538) (.w4 125472674267465082 155591093878984990 199919228010171162 217902918574870954))) (.seq (.w4 76633106623566366 155693826217543318 168815405555321702 493356473975534) (.seq (.w4 1759414031810562 97604697343335346 35677848984948110 171634609229075034) (.w4 154322025528363886 250447156005507366 1764211624278 0)))))))
def a26 : List (Nat × Nat) := [(703,1085456575470239763),(518,2623951160485525099504207027537706259645131170404868636716),(581,2942744672999667120048104840002290046890146196582237872224),(693,79762077296088294359287456389676540000),(410,1846954653401494931588017082306107572526614622890857606894567031046163)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : ReplayFast.Good4 f s26) : ReplayFast.Good4 f s27 := ReplayFast.splice4 h ok26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s27 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  have h24 := step23 h23
  have h25 := step24 h24
  have h26 := step25 h25
  have h27 := step26 h26
  exact h27

def outDec (w : Nat) : Nat := (List.range 41).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f310a018c8317862e0c5817b82a985470a8c14fe29ac52e8a5a148827b44f2892e123422ac44987d80fac1c9037786e50cc018c02fc856a0a8014fc29f053d0a7814ec29c05370a2211e423c01f90110017c00b0014 else 0x287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f9) else (if page < 3 then 0x28f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439 else (if page < 4 then 0x297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d1479 else 0x29f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9))) else (if page < 8 then (if page < 6 then 0x2a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f9 else (if page < 7 then 0x2af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d1539 else 0x2b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd1579)) else (if page < 9 then 0x2bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b9 else (if page < 10 then 0x2c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f9 else 0x2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d1639)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a else 0x2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba) else (if page < 14 then 0x2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa else (if page < 15 then 0x2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a else 0x2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a))) else (if page < 19 then (if page < 17 then 0x2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba else (if page < 18 then 0x307460e4c1c1837306c60d4c1a1833306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa else 0x30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b)) else (if page < 20 then 0x317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d else (if page < 21 then 0x31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd else 0x327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d else 0x337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d) else (if page < 25 then 0x33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd else (if page < 26 then 0x347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd else 0x34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d))) else (if page < 30 then (if page < 28 then 0x35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d else (if page < 29 then 0x35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad235a26b40d679ace359a6b30d651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd else 0x367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff)) else (if page < 31 then 0x37006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40 else (if page < 32 then 0x37826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b81 else 0x38027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc2)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x38867108e209c40387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c02 else (if page < 35 then 0x391a722ce449c88390e7218e429c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a0e329c6438c47180e2f9c5e38ba7170e2d9c5a38b27160e2b1c5538a8714ce291c5138a07138e269c4c38967128e249c48388e7118e229c44 else 0x39aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbd397872ece5d1cb9396e72d4e5a1cb2396272c0e571cad395872ace541ca7394c7294e521ca339447284e501c9f393c7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e)) else (if page < 37 then 0x3a4c7494e921d233a447484e901d1f3a3a7470e8d9d1a3a32745ce8a1d123a227440e879d0e3a18742ce851d073a0c7414e821d0139fc73f4e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139bc7374e6e1cda39b27360e6b9cd6 else (if page < 38 then 0x3aee75d8eba9d743ae675c4eb81d6e3ada75b0eb59d6a3ad2759ceb31d653ac87588eb01d5f3aba7570ead9d5a3ab27560eab1d553aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea11d403a7e74f8e9e9d3c3a7674e8e9c9d383a6a74d0e991d313a6074bce971d2d3a5874ace951d27 else 0x3b7e76f8ede9dbc3b7676e8edc9db83b6c76d4eda1db33b6476c4ed81daf3b5c76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b42767cecf1d9d3b387668ecc9d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75ecebc9d78))) else (if page < 42 then (if page < 40 then 0x3c22783cf071e0c3c167828f049e083c0a7810f019e023c0077e0efb9df63be877ccef91df03bde77b8ef51de93bd0779cef31de53bc8778cef11de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc0 else (if page < 41 then 0x3cd279a0f339e653cc87980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa794cf291e513c9e7938f269e4c3c967918f229e433c827900f1f9e3e3c7a78f0f1d9e383c6e78d8f1a9e343c6678c8f189e2f3c5878acf151e293c507898f119e223c42787cf0f1e1d3c38786cf0d1e183c2e7858f0a9e13 else 0x3d8e7b10f611ec03d7c7af0f5d9eba3d727ae0f5a9eb43d667abcf569eab3d547aa4f541ea73d4c7a94f519ea23d427a80f4f1e9d3d387a6cf4c9e983d2e7a50f499e8c3d147a24f441e873d0c7a14f421e833d047a00f3f1e7d3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cdc79b0f359e6a)) else (if page < 43 then 0x3fcc96a903b264b4a7095712a221a543c89a6525ea6273efa8415355a63e3eb2928cfa81fb4494898e125fa47c4a3484e909da3a14a1280d5287252042d283b1265249740268035006250f499694b526a1f6e4a48969522d25154256875d28926754c0c86fd273a15a49f87bf0f679ece3d9a7b30f651ec8 else (if page < 44 then 0x43d885f109ea1f642da885931ba40347ce8a1122aa01e4afa95c1327a0334a3c98b12dca0b8416286dd1589f704340974d25d24233f8c96f90d5a1ac3ed286551f12565488c8e31331a02947a484fd20b26624a0a868522625724834910d05324393fb488d12a89f90446c97e932220c1434e9868fd5250b else 0x20d1))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7991 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-7991)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 1, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2817) : wantedMask i=outRhs i := by
  by_cases he0_22 : i<1408
  · by_cases he0_11 : i<704
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := outPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := outPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := outPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
          · have h := outPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases he6_7 : i<448
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases he8_9 : i<576
          · have h := outPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases he11_16 : i<1024
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := outPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := outPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := outPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases he16_19 : i<1216
        · by_cases he16_17 : i<1088
          · have h := outPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
        · by_cases he19_20 : i<1280
          · have h := outPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := outPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := outPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := outPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
          · have h := outPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
        · by_cases he30_31 : i<1984
          · have h := outPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
    · by_cases he33_39 : i<2496
      · by_cases he33_36 : i<2304
        · by_cases he33_34 : i<2176
          · have h := outPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_37 : i<2368
          · have h := outPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
      · by_cases he39_42 : i<2688
        · by_cases he39_40 : i<2560
          · have h := outPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases he42_43 : i<2752
          · have h := outPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
  intro f
  dsimp only
  intro hr hi
  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr hi)
  intro i hiOut
  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)
  rw [CollectiveLeaf.outEq i hiOut]
  unfold CollectiveLeaf.outRhs
  split
  · exact hr _ (by assumption)
  split
  · exact hi _ (by omega)
  exact h _
