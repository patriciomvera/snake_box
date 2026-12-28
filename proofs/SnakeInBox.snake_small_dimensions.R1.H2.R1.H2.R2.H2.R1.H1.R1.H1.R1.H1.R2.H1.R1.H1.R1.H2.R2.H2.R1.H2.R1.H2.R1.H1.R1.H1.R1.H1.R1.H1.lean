import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3100c303000bf02d80b202c40af02b80ab029c0a502880a1026809502500930248091024008a0220087021806f01b006a01a0064018c062018005f017805c0168059015c056015004c012c04a01240480118045010c04200fc03e00f403c00ec02e00ac024006c01a00640180058014 else (if page < 2 then 0x4dc13504d013304c813004bc12e04b412c04a8129049c1260494124048811f047811d046c119045c116043810d043010b04281090420104040c102040410003fc0fb03d80f503a00e603940e403740dc036c0da03640d8035c0d603540d4034c0d203440d0033c0ce03300c803180c5 else 0x7841e007741d807541cb07281c907201c707181c207041c006fc1be06bc1a50668199066019706581940648191063818d063018b061818506101830608181060017205b816c05ac16a0598164057c15e056c157054414f053814d0514144050c141050013f04f813d04ec13a04e4138)) else (if page < 4 then 0xa0427009bc26e09b026909a02670998264098c262098025a0960257093c24c091c24108e023108c022e08ac226087021b0860217084420e083420b08282090820207081420308041ff07f81fd07f01f907e01f707d81f507cc1f207c41f007b81ed07b01eb07a81e8079c1e5078c1e2 else (if page < 5 then 0xc103030c083010c002fe0bf42fc0bec2fa0be42f70bcc2f10bac2d70b542d40b4c2d20b442cf0b382cb0b242c80b182c50b102c00aec2b60ad42b40acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa02a70a942a40a8c2a20a842a00a7c29e0a7429b0a682990a602970a582950a50293 else 0xf403cd0f2c3ca0f203c60f103c20f043c00efc3b90ee03b70ed83b50ed03b20ec03ae0eb43ac0eac3aa0ea439e0e743990e5038b0e283890e203870e1836e0db436c0dac36a0da43680d983650d883600d7c35e0d4434f0d3834d0cf833d0cdc3310cc032f0c903160c503130c18305))) else (if page < 9 then (if page < 7 then 0x11d447411cc47211b0466118445e116c45a1160452114044d113044a112444511104431108441110043b10e843910e043610d443410cc43210bc42c10ac41e106c417105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f30fc83f10fc03dc0f683d90f603d60f543d2 else (if page < 8 then 0x1468517144850f143850d143050b14285091420507141850513b84ed13b04eb13a84e913a04e713984e4138c4e213844df132c4c913084bf12f84bd12f04b812d84b512c84b012b84ad12b04ab12a84a01258494124048f123448b12204871214484120c47e11f447c11ec47a11e4478 else 0x1654594164c591164058f162c5861614584160c581160057f15f857d15f057815dc57615d457415cc56d15b056b15a856915a0565158055e15745521544550153c54e153454c1518541150053f14f853d14f053b14e853914e053714b052a149c525148c521148051f147851d147051b)) else (if page < 10 then 0x18c863118c062f18b862918a06271898625183460117fc5fd17e85f917e05f717d85f417cc5f217c05ee17b45eb17a05e4178c5de17745d417445cf17345ca17205c4170c5c216ec5b616d45b416cc5b216c45ae16b45ac16ac5aa16a45a816885a1167c59e167459c166c59a1664598 else (if page < 11 then 0x1af86bc1aec6ba1ae46b81adc6b61ad46b41acc6b21ac46ac1aac6aa1a9c6a41a8869f1a686991a586951a506931a486911a4068e1a246861a146841a0c68219f067419b866a19a4668199c6661994664198c661198065f197865d196c6591958654194c652194464c19286491910633 else 0x1d607571d587551d507441d0c73f1ce07351cd07331cc872f1ca87291c9c7261c947241c8c7221c847201c7c71e1c7071b1c687191c607171c587151c507131c487111c2c70a1c247081c1c6f21bc46f01bbc6ee1bb46e91ba06e71b986e51b906de1b486cd1b306cb1b286c31b046bf)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1f507d31f487d11f407cf1f387cd1f307cb1f287c91f207c71f187c51f107c31f087be1ef07bb1ee87b91ed87af1eb47971e587951e507921e4478f1e3878d1e3078a1e247881e1c7861e147841e0c7821e0077f1df877d1de47781ddc7741da47641d887611d8075f1d7475b1d68759 else (if page < 14 then 0x211c846211483920dc83620d483420ac82a20a4828209c8262094824208c8222084820207c81d206881720588152048811203480b20248072014804200c80220047fd1fec7f91fe07f61fd07f31fc87f11fc07ef1fb87ed1fb07eb1fa87e61f947de1f707db1f687d91f607d71f587d5 else 0x23948e4238c8e1237c8de23708db23688d923608d723588d523508d323488cf23388cb22fc8be22f48bc22ec8b922d88ad22ac8aa22a48a8223c88e223488c222c88a2224888221c8852210883220888121d487421cc87221c487021bc862218085f215c854214c8522144850213c848)) else (if page < 16 then 0x25cc97225c497025bc96d25b096b259c9662590962258095e257495c256c95a2564958255c9562554954254c951254094f253894d24fc93e24f493824bc92e24b492c24ac92a247891d247091b2468919246091724589152450913244890923e88f123c08ef23b88ed23b08eb23a48e8 else (if page < 17 then 0x2838a0d2830a0a2824a072818a0127ec9fa27dc9ee27b49ec27ac9ea279c9e627949e4278c9e227849e0277c9de27749dc276c9d9275c9d627509d027249c327089c126f49b926dc9b626d49b226c09ad26b09ab26a89a926949a0267899d267099b26689962654994264c97c25e8975 else 0x29cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662994a64298ca622984a60297ca5e2970a5b2968a592960a51293ca4d292ca48291ca462910a432908a412900a3e28f4a3c28eca3a28e0a3728d4a3428cca3228c4a3028bca2e28b0a2b28a4a282888a212854a122840a0f))) else (if page < 21 then (if page < 19 then 0x2c94b242c8cb222c48b102c3cb0a2c10aff2bf8af82bdcaf22bc0aef2bb4aea2ba4ae32b84ad52b34ac52b10abc2adcab52accaaf2ab4aab2aa4aa32a84a9f2a74a9b2a64a972a54a912a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a8029fca7e29f4a7c29e4a7829dca7629d4a74 else (if page < 20 then 0x300cbff2ff4bfb2fe4bf32fc4bef2fb4beb2fa4be32f84bdf2f64bd72f54bd32f44bcf2f24bc72f14bbf2ef0bb82eccbb12ebcba32e5cb952e04b7f2df4b792ddcb752dccb6d2dacb692d9cb652d8cb5e2d70b572d54b532d44b4b2d1cb452cfcb3c2ce8b312cc0b2c2cacb2a2ca4b28 else 0x3594d533544d4134f8d3c34d8d3434c4d3034b0d28341cd0533f8cf833d8cda3334cc8327cc9d324cc91322cc89321cc833204c7f31f4c7931dcc7531ccc7131b4c6b31a4c67315cc493114c433104c3d30ecc3930dcc3130bcc2a30a0c263090c1e3070c1a304cc11303cc09301cc05)) else (if page < 23 then (if page < 22 then 0x3b28ec83b1cec23b00ebf3af4ebb3ae4eb73ad8eb53ac0eab3aa8ea93a9cea43a84e9f3a74e9c3a6ce8c3a2ce8639f4e7939d0e6f39ace653980e50393ce4a38e4e3838a8e1e3864e143840e0237f4dfc3770dd53738dcd3680d9f3668d7f35f4d7b35dcd7435b8d6d35b0d68359cd66 else 0x40a1021408101a406500a40210053ffcffe3fe4ff83fdcff63fa8fe63f84fdf3f64fd83f48fd03f10fbd3ed4fb33eb0fa63e90f813dfcf7e3de4f783ddcf733dc8f713dc0f623d70f4e3d28f473d10f3e3cf4f373cd8f353c90f153c44f013becef93bb4edb3b50ed33b44ecd3b30ecb) else (if page < 24 then 0x43790dc43690d8435d0d1433d0cd43310c843190c4430d0c243050bd42e90b942e10b442cd0b142c10ad42a50a642950a242850a0426d097424d08f423508b422508741f907d41e507841dd07441cd07241a90694195064418d060417d05e41690594161057415504f412904440f5033 else 0x46991a3468119d465d196463d189462118245f117a45e517545c116b45a9162457115a454d14e453514b4525147450513f44ed13744c513044bd12d44a9124448d12244751174459115444510a4425108441d10644050fe43f50fc43dd0f243c50f043bd0ee43a50e843990e4438d0e2))))) else (if page < 38 then (if page < 31 then (if page < 28 then (if page < 26 then 0x49c126c49a9264498d262497d25e496d2584949250493924a490d242490523f48e923948e1236488d221487d21c484d212484120f482d20848091fe47f11fa47c91ef47b91ec47ad1e8478d1df47791dd476d1d847551d1473d1ce47251c5470d1c246ed1b846dd1b546cd1af46ad1a8 else (if page < 27 then 0x4c9d3264c953224c8131f4c7931d4c713184c593154c513124c4130e4c213064c153044c092ff4be92f84bd92f44ba52e74b952e44b8d2dd4b612d64b552d24b452cb4b212c64b092be4ae52b64ad12b04ab12a74a912a34a8529f4a692984a512904a352874a1528149f527749d5271 else 0x4fdd3f64fd53f44fcd3f04fbd3ee4fb53ec4fad3ea4fa53e74f993e44f8d3e24f853e04f7d3b54ec53ab4ea13a44e713944e4d38d4e293884e0937f4df537b4dcd3724dc536f4da93674d993634d8935c4d613564d513524d2d3494d1d3464d1533f4ced3394cdd3354cc132b4ca9329)) else (if page < 29 then 0x513d44e513544c5129449512144751194455109441510143f50f943c50e943950e143750d943550d143250c543050bd42d50b142b50a542850994255091421508141f507541c506d41a5065418505d4165051412504140f503940d503140a501d40150013ff4ff53fc4fed3fa4fe53f8 else (if page < 30 then 0x528d4a252854a0527d49e527549b5269499525d4965255494524d4925245490523d48d523148a52214875215484520d482520548051fd47e51f547c51e947951e147751d947451cd47151c146f51b946d51b146951a1467517d45e517545c516d45a5165458515d4565155454514d452 else 0x5429509542150754195055411503540550053fd4fe53f54fc53ed4fa53e54f053ad4e8539d4e653914e353894e153814de53754dc536d4da53654d4534d4d253454d0533d4ce53354cc532d4ca53254c8531d4c653154c4530d4c252f94bc52d94af52b14ab52a94a8529d4a652954a4))) else (if page < 34 then (if page < 32 then 0x57055b956c15ae56ad5a3568159f5675597564d5915625587560958055f957a55e557655bd56e55b156155715585559555553d54d552d54a5511542550553f54d953354c953154c152e54b552954995255491522548151d547151a5465518545d514544d5125445510543d50e543550b else (if page < 33 then 0x59f967d59ed67959e167459cd67059ad669599d664598965e597565c5969659595d654594d6525945650593964d59296495919645590d64058fd63d58f163758d563458c562c589d624588d622588561f587161a5865614582d60a580d5ff57b95e157795d657515cf571d5c657155c2 else 0x5d6d7595d5d74f5d2d74a5d257485d0d7405cf17395cd57315cad72a5ca57275c897205c7d71e5c6570f5c317095c157045c0d7005bed6fa5be16f45b9d6e45b796dc5b616d65b396cd5b256c25afd6b65acd6b05aad6a85a8d69b5a616965a5568d5a3168b5a256885a196855a11683)) else (if page < 36 then (if page < 35 then 0x60118005ffd7fe5ff17fa5fe17f75fcd7f25fc57ed5fa97e95fa17e35f857d45f4d7d05f357cc5f297c95f197c55f057b85ecd7b25ec57af5eb57aa5ea57a75e997a25e8579f5e657955e517915e3978b5e297865e157845e097805de17765dd57745dcd7705d997645d897605d7d75e else 0x638d8db63618d663458cf632d8ca63258c663158c062f98b962dd8b462b58a862858996245883620187d61f187b61e587161c186c61a18666185860617d85d616d85a61658586149851613d84160d583460cd82c60a982760998246089821608181d607181a6055814603180b6029808) else (if page < 37 then 0x66a59a666959a46679996664998865fd97e65f597c65e997965d196f65a995d65699596561957654594e652d945650993e64f193864d593464b592b64a99286491923647d91d646d91a645d9146449911644190d643190b6425908640590063ed8fa63e58f663d18f363bd8e863958e4 else 0x6a99aa36a89aa06a71a9a6a65a966a35a8c6a2da8a6a25a8469e9a7769c9a6d699da66698da60696da556949a486915a3b68dda3368bda236885a206875a176851a116841a0f6831a0a6825a0867ed9ec67a59e767819df67699d467399ca67259c867199c5670d9ba66e19b766bd9ad)))) else (if page < 44 then (if page < 41 then (if page < 39 then 0x6d75b566d4db526d41b4f6d39b4b6d21b466d09b406cf5b3b6ce1b376cd9b356cbdb2e6cb1b296c9db266c95b236c85b206c7db1e6c5db156c4db116c41b0d6c2db046c09aea6ba5ae66b91ae36b85ade6b69ad86b59ad36b49ad16b41acf6b29ac96b19ac16afdabc6aedaaf6ab5aac else (if page < 40 then 0x7041c0a7015c037009c017001bff6ff9bfd6fedbf56fd1bf26fbdbed6fb1bea6fa1be76f79bdb6f59bd36f31bca6f19bc26f05bc06ef9bbc6eedbba6ee5bb36ec1baf6ea9ba56e91b9e6e71b996e4db8f6e31b896e21b876e05b806dfdb7d6dd9b726dbdb696da1b666d95b646d81b5f else 0x7375cd8735dcd47319cc472f9cb972e1cb772d5cb472c9caf72b9cac72a9ca972a1ca37281c8a7225c8471fdc7871ddc7571c1c687195c617181c5e716dc517141c4b7129c477119c3d70e5c3670d5c3170c1c2e70b5c2c70a9c267095c247085c1f7079c1d7071c1a7065c15704dc11)) else (if page < 42 then 0x76dddb476c5dad76a9da9768dda17679d9d7671d997659d957651d92762dd7975ddd7575d1d6d75a5d687585d587555d4d7531d4174f9d3c74e1d3674c9d3074bdd2e748dd207475d1a7465d177459d137449d0e7419d057411d0273edcfa73ddcf073bdced73a9ce97389ce1737dcde else (if page < 43 then 0x79b5e6c79ade6a79a1e677999e647955e4e7935e4c790de427905e4078f9e3d78d1e3278bde2a789de267891e217879e187859e13783de0d7825e087811e037805e0077fddfe77e5df777d5dee77a5de37789dde7771ddb7769dd9775ddd47741dcf7731dc97715dc176fddbd76f1dbb else 0x7d95f617d81f5e7d69f547d45f4d7d2df417cf9f387cc9f307cbdf2e7cb5f2b7ca9f287c91f217c81f1d7c71f1b7c55f137c41f0f7c39f087c01ef77bd9ef57bd1ef37bc5eef7b85ed97b3dece7b29ec97afdebc7aedeb87ad9eb27ac5eae7ab5eac7aadea57a91e9079fde7d79f1e74))) else (if page < 47 then (if page < 45 then 0x815204d810a04180ea03780c6025806a018805e011801e006800a0017ff1ffa7fddff67fd5ff37fb5fea7f91fe37f65fd87f4dfd17f35fcc7f15fc47f0dfc17f01fbf7ef5fba7ec5fb07eb9fa67e71f9b7e51f907e3df8d7e2df857e0df817df5f7b7de9f797dddf747dcdf717dc1f6c else (if page < 46 then 0x84f613984e213784da13584ce13084ba12c84ae12a84a612884961248486120847611c846a118844210d842a10783f20fb83e60ec83aa0e1837e0de83560d3834a0d183260c282da0b2828e099824a090822a08781fa07a81e207681d207381c606e81b206a81a6064818a05f817205b else 0x881220187f61f987a61e8879a1de87761dc876a1d787561d4874e1d087161c487061c086fe1be86d61ab86a21a786961a0864e190863e18a861217f85fa17b85e617685b21658592162857a15c856e15885521538546150853e14e853214b852a1498522147851a1458512142850613f)) else (if page < 49 then (if page < 48 then 0x8b3a2c98b0e2c28b062c08afe2bd8ae62b48ac22ac8aa22a58a7a29b8a662978a562898a0e2828a0227a89e627789ce27289c226f89ae267899a2658952253893e24c892a249891e24388fe23e88ee23888da235889e224888a221888221f887a21c886e219884a20f88322098822207 else 0x8e623978e4e3918e3a38b8e2a3898e1e3868e063808dee3768dd63748dca36e8db636c8dae36a8d9e3628d863608d7a35d8d723578d5a34c8d123438d0a33c8ce23338cc632a8ca23278c7e31a8c563068bf22fa8be62f88bda2f58bce2f18bc22ed8bb22e78b9a2e18b762dc8b6e2d9) else (if page < 50 then 0x901a40290063ff8ffa3fd8fe23f48fce3f08fba3ed8fb23eb8fa63e58f923e18f823de8f763db8f6a3d98f623d78f5a3d48f4e3d18f3e3cd8f323cb8f2a3c88f1e3c58f0e3c18f023bf8efa3bc8eee3ba8ee63b88eda3b58eca3b08eb63ac8eae3aa8ea63a88e9a3a58e9239e8e6e399 else 0x24ba92ae4a1917e454913a44b912a449911e4469116444910644090fe43e90f643c90ee43990e243790da43390ca43190c242f90b642c90a2427908a420907a41d9072418905e415904e4129046410903e40c902e40a9026408))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3251 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 51, refAt (3200+i.val)<9403 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3251) : refAt i<9403 := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
        · by_cases he6_7 : i<448
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
          · by_cases he10_11 : i<704
            · have h := inPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := inPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases he19_20 : i<1280
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_38 : i<2432
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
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
          · by_cases he29_30 : i<1920
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
      · by_cases he31_34 : i<2176
        · by_cases he31_32 : i<2048
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
          · by_cases he36_37 : i<2368
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
    · by_cases he38_44 : i<2816
      · by_cases he38_41 : i<2624
        · by_cases he38_39 : i<2496
          · have h := inPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_42 : i<2688
          · have h := inPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
      · by_cases he44_47 : i<3008
        · by_cases he44_45 : i<2880
          · have h := inPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4349, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3251) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4349, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 337144970985412045 435948189663434138 347422574075491019 163896856248263006) (.w4 149396342539094070 198375535111254634 457472246110554134 267901512422196022)) (.seq (.w4 194574463426174390 277612390397063270 160800898075661774 376824696364008094) (.w4 25551561709531718 355550164980663862 106059585437249886 70787555601398))) (.seq (.seq (.w4 10498590321881798 272971858615140858 272544140232955290 457056682422244794) (.w4 456910078199536650 353894685178835526 252279642363463142 36077870667078730)) (.seq (.w4 409630317609419074 63826360234749842 155880656130868278 274376098182270222) (.w4 376832805085846974 259598215278829134 196407637057672634 337141526421249602)))) (.seq (.seq (.seq (.w4 435948189663434138 419054407944417899 74805877171496370 265369306886768694) (.w4 194153260444625698 163327047127344366 164875782648574530 212025980704993898)) (.seq (.w4 268042705105395134 196403123057008338 376825344628170306 77480860215221838) (.w4 395967751958500794 435940308286898998 283810964503474882 83782149733298874))) (.seq (.seq (.w4 337428352592449670 336305802847917234 154613378921731454 277618541031131190) (.w4 196403122962111790 165157807113182786 134056046171461118 395973081845536262)) (.seq (.w4 56506627942979002 164030700172412390 37788030682079478 259591583624659970) (.seq (.w4 376825344720048630 194579866272341582 383025735786377318 252567242336441646) (.w4 148833687515148990 111819291130399814 191905828377136454 16260039710018494)))))) (.seq (.seq (.seq (.seq (.w4 383021986098388246 198093055031183946 72415491624732694 194581661855718830) (.w4 37788030682083430 36100323257418218 283811097491734850 42158585335458262)) (.seq (.w4 259604116506358462 53177530079187446 335028569728289101 336298084711474550) (.w4 18093844840655314 17240593628594646 37928768144737058 42151223540909106))) (.seq (.seq (.w4 259598215297569270 272544139947741662 272971858462059142 195707561520733194) (.w4 194579866272340990 452828691037237350 53177534558052226 115342469984358033)) (.seq (.w4 53134327143018574 267333069076369122 277612875788395886 77484008444859854) (.w4 395967751958500794 452836812575809410 66223032612925542 336436408360710114)))) (.seq (.seq (.seq (.w4 324061722965382322 67070581108845398 28219754069426750 492600537317990) (.w4 36100318997185594 272824558280966466 261850092422241906 259316731716506054)) (.seq (.w4 129694507056307406 23585218287834554 376838573155365570 92680508957597262) (.w4 194574351660297206 168682038217748582 272552089994338178 133361635143299654))) (.seq (.seq (.w4 359666567996444438 457191655937477946 92683794518052842 262131511677618330) (.w4 196412468842274242 168681574410034754 396014051735450182 456906465742762553)) (.seq (.w4 153478042936717883 193172805003584934 148833687789213190 112811394403076822) (.seq (.w4 6972362035104702 72837695713911022 335590188251427050 25967791044232726) (.w4 37789173117550610 192458586455737426 455220162885652626 10920987711051270))))))) (.seq (.seq (.seq (.seq (.seq (.w4 272687170978513578 254812930240358870 252137182785380050 79309734512898750) (.w4 119981515837871566 187968219540955010 447312755802976954 453532610048886222)) (.seq (.w4 91000120369157470 194160239419787594 277612983095341650 457052688050101550) (.w4 79314235616727486 194572384666195406 453293569703359162 83108246470200761))) (.seq (.seq (.w4 83960273497296330 336869027570190398 162344281387897166 262835731561781130) (.w4 79309734512889446 119981515837871566 435940308237233142 195700625148547514)) (.seq (.w4 336898057606214330 105345590202802405 91979948260660574 452649707585212858) (.w4 198371699681723478 453258183226893670 196407637228852634 252137182785379906)))) (.seq (.seq (.seq (.w4 456912917168853690 454666326077189110 395969800845202930 435940308225826690) (.w4 252137182794421710 396013927342609082 455228607034234205 217160032387118)) (.seq (.w4 448895892153370614 376832912227369258 196412468842274382 168681574410034754) (.w4 452834557905547962 334159681834791614 285069656184130822 635258299164026))) (.seq (.seq (.w4 70441288389296142 274376098054342650 435940308214553802 272544139947744978) (.w4 395978871433925202 168687578767100058 252145029871375802 420039184110367367)) (.seq (.w4 157147250976040166 198373078406860730 196403123057008338 252137182612758082) (.seq (.w4 452836812575804358 334046301327962214 447655703567967511 159528208752913101) (.w4 118723042936294858 27374079468054994 333487703006315306 23587189623819482)))))) (.seq (.seq (.seq (.seq (.w4 56516373141071126 634179854598378 71285717721481230 71719432000832002) (.w4 455080700977295966 448887955110300234 190781354269148354 376832628987076166)) (.seq (.w4 259457473495506510 262835731732567450 168677838031884766 456910249807254970) (.w4 395969959758601794 161640310533302919 18788740319215814 84516179793227494))) (.seq (.seq (.w4 455499138076845350 115907554420790654 63829396663767590 357686476351935886) (.w4 7812070983409494 438340799554458974 260161616224261638 272971858684353810)) (.seq (.w4 259457473499831306 165022399712795950 272544139900817854 194574725526260278) (.w4 452836812569653350 395967116494177990 83532421923123371 447339980512112366)))) (.seq (.seq (.seq (.w4 71859864634590670 252559893474780526 277612862903492030 129703543575616814) (.w4 272544140061775290 383019881688928850 187968219540951738 288982626136699578)) (.seq (.w4 71566840599741166 492604855748282 447194470943360058 141658206976409910) (.w4 257205463177963366 165022726189817038 457045712993856502 438336208413589570))) (.seq (.seq (.w4 79318878530636342 196404312638958214 195703477178539586 376838568857771006) (.w4 354912468833088070 115478538842475969 119003779343910966 282254889265340654)) (.seq (.w4 186407943664644758 69735998858264590 40614660723640238 2332998384682446) (.seq (.w4 106054998406660766 262131563023511722 259175792379374038 129703543670512846) (.w4 159819502152783290 91980266027288782 438368029804145286 0))))))))
def a0 : List (Nat × Nat) := [(3250,500954135312044671188533000644798613553181),(642,4340943268934249627769969555955756),(2813,69275742707728),(3223,8892037788392416354377),(2373,596749668410752704130902286380),(3180,628912229826375355538927247371),(2721,86867928752144),(3114,49269483051414424610406416)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 435948189646140089 335211741535711403 281828746790373337 165016567031867318) (.w4 335167619414428170 195700625433112746 194577895038327806 274522290519879782)) (.seq (.w4 453642339305335798 335172361223475790 395969959693594794 196412468842271418) (.w4 452836812576857666 428485467896126462 165157652530401222 267904097706128074))) (.seq (.seq (.w4 252137182790229430 56795893938462418 119134492199421722 1337738612116694) (.w4 192471819168317738 1479163517283262 19070112213958658 376824687496470138)) (.seq (.w4 168685594572430926 452831156348328970 143354610885046970 164174233829585582) (.w4 190781689405842798 196412468842274342 1485438243905090 6122082934272006)))) (.seq (.seq (.seq (.w4 158971370448814250 383869829929173050 457052701174469306 297705262337039982) (.w4 297765403287159094 23587485807346373 338416366957564466 297736081904569566)) (.seq (.w4 267894713242818046 252137182790229430 25692909011934930 46526940489252870) (.w4 194573239116562434 448606798042837094 158971370448814250 383869829929173050))) (.seq (.seq (.w4 274100206713508538 452833157526264906 1309989873463994 429184895669305654) (.w4 55667730650174962 136317544003744206 56800777447346622 494000697312778)) (.seq (.w4 6825967901278230 2041275554791598 274094580326800934 272971858592472690) (.seq (.w4 262835576890661962 383866350889539002 457052701174469306 287431425687101314) (.w4 456344396360124470 271555356883363030 277612635263145866 134060478763701710)))))) (.seq (.seq (.seq (.seq (.w4 252137182854583518 435948189419114830 154152861005848450 149395109637198130) (.w4 194157456474443066 394852056807702962 331794502187417662 134057214386573862)) (.seq (.w4 252280235201079114 254810215822204526 272544140232955290 457056708192048570) (.w4 18376530999582594 212719018639402 6825791860441266 6122082934272006))) (.seq (.seq (.w4 272974178073391642 394888151721384970 23997028117840921 114639457155224974) (.w4 77760531164760118 192463516878966022 72418781744932226 37367536237226966)) (.seq (.w4 6122289049436182 274094545728516634 261850036529602166 252561753293659418) (.w4 435940308214684878 262835576890662610 187963576734913978 29639060781606254)))) (.seq (.seq (.seq (.w4 333022168258261694 74244713976106442 55812505176573974 53983626628105774) (.w4 52848660299579430 775475674023434 6263026537791494 23584848687857838)) (.seq (.w4 117590262786233694 272686582670235142 376829618226273902 252137182777908814) (.w4 457052700909841054 119987026210000674 68333872509951874 456910194051847390))) (.seq (.seq (.w4 198062957353185862 19357093643224930 63542991087153238 74244026712532354) (.w4 77767738448227678 274376102547754246 254813222287774250 252137182782102726)) (.seq (.w4 136309405416103634 283800806981965262 187957001082833450 452836812575810926) (.seq (.w4 68373360421449830 306174614265071385 72411523144689966 456912586385597654) (.w4 252567242068011678 35959189866787518 394843346816927398 160800356719334918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160941167384396122 212946649940786 1477784578490546 6122082934272006) (.w4 2193145845721390 197675996521894586 195705766327297238 194577895038327806)) (.seq (.w4 376838573403222118 394881915526001222 18366708652253077 163615699212115578) (.w4 28785727903313758 46526940484796454 271564303173615618 23578676819864222))) (.seq (.seq (.w4 187965041268040982 196406859616036206 456917559787986498 272974178073391806) (.w4 353581451065367562 19353661827779094 53976600338304454 448747303576078890)) (.seq (.w4 20342462018948178 193585057698098834 162064086211953242 56800777134612826) (.w4 54396918694871770 46513785018450710 6825770332913686 370913717138161842)))) (.seq (.seq (.seq (.w4 334045335633462066 187965041268035934 272687171092161902 376829510840688202) (.w4 194577426941288014 195703794945175654 383866411019088570 457052701174469306)) (.seq (.w4 186409485841900911 194153273021371614 192458577751900710 42292918925595950) (.w4 451286076091343074 70720792171972566 63122711295098898 61010605359571258))) (.seq (.seq (.w4 272971858695364218 456910193979497674 452828016659083366 337141689630006282) (.w4 456801922332657351 274236326927337005 775789519245866 274509053010706626)) (.seq (.w4 272971858441998758 252567242068011678 24955051956449982 23574408046248290) (.seq (.w4 141666221401773406 190778996330796550 16678176257815182 6122271869566982) (.w4 274508533331853482 272971858695363590 196412468842273934 158970687713517122)))))) (.seq (.seq (.seq (.seq (.w4 457052700909841054 456906117997995374 353886112057242182 252273586424066738) (.w4 254810215822204526 6262824723490158 370913858867103310 197665864847140118)) (.seq (.w4 196406859616028358 456917559787986498 376829773015362206 456665672913990214) (.w4 89590245401760945 110975282812618814 336298136576789826 141661918065656426))) (.seq (.seq (.w4 193173861581263218 161919672242214406 161779033536267018 456628603148503594) (.w4 10075931000639926 7248614181897906 1478115168289830 211121308238046)) (.seq (.w4 6122271875596290 23574407965769790 2046429821080026 383871788140140018) (.w4 195709425614262970 259457482031437262 376838568920030350 252566726936564166)))) (.seq (.seq (.seq (.w4 252139587976109606 274235326384512002 405578325541695591 276340912488786618) (.w4 171354066233921290 252139497722811510 162213259225929610 292111400056890246)) (.seq (.w4 74241308001242710 453108134184553198 79449501323962078 384992877752945250) (.w4 155870352924284010 435942064765736566 124352254041362946 74525278344645218))) (.seq (.seq (.w4 208368218958141034 272546433761488090 252559893456687622 157287922987937894) (.w4 209353385684309838 435942064868373070 269171100432380487 348687897359617814)) (.seq (.w4 155026589120672306 74805121267075862 74664774547474518 276351821677660242) (.seq (.w4 202034276020457470 252559893456690726 277753905390235750 302386860344709454) (.w4 74241307955628370 405229068215455570 73959944652792210 13944829052990))))))))
def a1 : List (Nat × Nat) := [(2115,13293781002251262432297764748425019403),(3097,794697),(2881,4315542687433453884781239139273276027829485632),(1437,42374254045433152271876328416048693264),(3219,5172519586804258492765383359315984),(3217,4138089456292123934205671693991952),(2507,23295503694156278056339885241064849781556257562670),(2480,79924397301297727086366004482189435018),(3246,741900468889931341511766399482212941701258)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 451816467103289649 456916563317952730 119842367558717238 409483704810279918) (.w4 352903386078055010 252559893456690726 352939193250426982 276350546251951077)) (.seq (.w4 170930762859359350 271559157942265646 252559893456687622 202359143238152294) (.w4 280429360621364465 413007558047506206 407086979799781686 156573310058433870))) (.seq (.seq (.w4 208648538617612358 403993319194175694 272546433527916666 252559893456687622) (.w4 452832633542488166 129973924883247687 184442884593095030 271566803033855790)) (.seq (.w4 252559893456690754 211328661794828390 185610866602612198 267762853495648125) (.w4 420564820194045314 414544829721413702 197249090023002110 371025224273304882)))) (.seq (.seq (.seq (.w4 197248741899047710 424364732486718618 123781152962185894 124344128683838942) (.w4 74524728609147738 271565819541137002 162207662845792774 79450270247623986)) (.seq (.w4 211321889669551991 105344378817810766 424365161864695118 82967869749660326) (.w4 103092467341921726 138560307271764302 271565819541129286 162207662845792774))) (.seq (.seq (.w4 102786503493099222 363186023089246510 144047244087734046 77619940026551630) (.w4 162352489284963942 155874793744707686 261714967513107722 446220883623353610)) (.seq (.w4 435942657392315314 133634379244576466 299537237648155622 347977457987424370) (.seq (.w4 73961319079808834 138559852017815862 144057655091202118 166012531322850638) (.w4 133640113267618190 117458089274183434 162348980140970318 262976017994428518)))))) (.seq (.seq (.seq (.seq (.w4 427742432213016274 367262647337028942 156578163311582758 155036136825859595) (.w4 346005389422562602 277753458566704818 104500009747025230 447901637659757867)) (.seq (.w4 119842367344021002 93532716380263426 129412898844909094 172203640031252234) (.w4 185576171841196690 102249124770918959 124626200736769030 339644612646211918))) (.seq (.seq (.w4 212025980556086370 17393433315482634 131522587043631934 84093318737627438) (.w4 181772333968197750 104505953998811654 212302821402549506 435939943135911502)) (.seq (.w4 36381613902308327 252565154795029510 57209799788928002 31913975684203410) (.seq (.w4 159950997013730109 73399623171253222 63402665921947574 352567459120174) (.w4 438621900922229830 141234620435995798 10485013901938186 176420920777847082))))) (.seq (.seq (.seq (.w4 79449501433404686 364443684324052990 162348980192488170 435942700523789318) (.w4 277612721172058626 159813437845082446 442690493489124247 141234452965168106)) (.seq (.w4 114784257580675234 137854635508698982 261568608797790026 271560691515991814) (.w4 135464589463199310 320533287292281831 155875055908625850 166282624892438647))) (.seq (.seq (.w4 338837862120620034 159951005262877274 438049613980701306 114916366306969654) (.w4 74521228135960418 144057655093435846 10485014135901518 265226275917992558)) (.seq (.w4 428196134289480974 129412254573208550 197257383362630550 162348980192485078) (.seq (.w4 435942700523789318 176457651416666558 185004206705814961 162349010217932418) (.w4 212029313646145638 155035345551989770 312228392362909486 119846404913563714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162349010210722942 212029313646145638 169777599561014282 440870909364604238) (.w4 125893684419831310 74241308010942774 74382023965608006 262832214002179758)) (.seq (.w4 252559893474780082 339639798273085774 136729105203399818 73961336272528390) (.w4 162349401247517546 262840563399989130 130396137091436878 411771281555131726))) (.seq (.seq (.w4 177119037499712681 272547631740425350 17393433535684218 124205504343354611) (.w4 162212696652195634 29766599717465691 396390578541237162 151650160965391162)) (.seq (.w4 10493320470007042 252561753140428866 99723284813746391 124204632441292878) (.seq (.w4 73961748785311315 154331010599031610 439034170625954834 13722603435667026) (.w4 411732369411342338 74522817341886594 280568749610184154 412431280770454594))))) (.seq (.seq (.seq (.w4 119841160513924558 412713004664163962 212307880785810418 261568703333080430) (.w4 155879771491471970 271558367822550658 252559893476089410 262976017994428518)) (.seq (.w4 198797387036660631 93531267844384954 371060411897811318 435942077696908838) (.w4 414414996360374458 77621060706841034 157278221555408178 111543000352075267))) (.seq (.seq (.w4 82695315678366374 99857060155302918 75648949182204786 73959824445607366) (.w4 271561954212519366 162213259225929610 129416597002329394 79449166328827606)) (.seq (.w4 313214627571796890 124062353093234774 173745452442919942 357696681298167846) (.seq (.w4 14005628536435206 23715454381393674 442972990673190922 143915667757412530) (.w4 412013994472443822 277609645984783366 261709337742089942 93524860647838618)))))) (.seq (.seq (.seq (.seq (.w4 414406995515345818 435940037545890822 426089225206835386 252561753107011202) (.w4 404843572385590719 83537992544490422 293938501573609098 366840288798645254)) (.seq (.w4 23714337664603034 38921623103281042 352993044235915 379647232534446986) (.w4 20618821635478062 38925466844856710 118858368921830050 2334742225554750))) (.seq (.seq (.w4 93522485907100638 167412746409021022 426089225126876058 271560691359094402) (.w4 435942700523789318 204680140209989818 413000372360000006 416234697393898542)) (.seq (.w4 266639753987817482 394568477533209982 131664385327049254 124344128721981698) (.seq (.w4 74522757241446986 73828682033602270 133635045202528322 93524040396647082) (.w4 202879087582060206 414407184651982698 272546433503799482 252559893476086278))))) (.seq (.seq (.seq (.w4 262972874078367846 155880385618285463 185290771262638199 435940389998233718) (.w4 165544797898221762 367116064295818370 159815735653372822 162072972837426071)) (.seq (.w4 432135117298795566 392868713776622598 24279074442120114 131673679330346366) (.w4 83813381329064246 267201660425801166 163187392002071950 73825903308905818))) (.seq (.seq (.w4 384286566318409794 135463799201672118 195842608264843618 252139497722811510) (.w4 252559893476089418 209532700547035238 93106900586665509 163190823635853862)) (.seq (.w4 383298895657631746 380765994154537630 208931074452564650 252136426808350274) (.seq (.w4 87055901561921102 271561417018640438 154148939510388618 267194505024966030) (.w4 348683331606752374 324767374 0 0))))))))
def a2 : List (Nat × Nat) := [(3217,39880977963000443543683548365359267856),(1318,623989487283605451291071758409),(1501,1563334790866987860500735130078670690749099127200060653584),(3015,862817858327574697026242469870381781389638505258619700203497432924176),(1401,190832564233444763141670738873968518537899875731095568),(2946,347125402995705085200218564965716376231982),(842,105325098501033987995301181945303977572612423175186291013765439626),(3211,190836674729116838381543838387189006584497066828218384),(792,14463116650233478586441),(226,32429141702766752610760884509905664040894405492748),(2297,190836766273678602602955150938686072410274378939965486),(2876,5760590582562942772861914543497228),(1440,5152356023676799179120848881467465),(3027,345768925826006578551920166799309579821072),(1253,2676352148730969024019166811313289096073551888),(1488,190836675097081858244348912527105057922547534329536528),(2477,11404501691501761581106616619720432662215036130861886378947024658859103398746709230794234524293747170398918873754321142652944)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74806706096907957 115900897290291286 74382049735414266 271561417369924130) (.w4 319979983672252298 348717068707372754 267198314542999897 431443924148490654)) (.seq (.w4 78464192859017466 372501901802146626 203333928822842421 203300702877853061) (.w4 119561429150143526 123500906586117182 124204855838714782 105345594531055678))) (.seq (.seq (.w4 155871679799693830 252561753140436318 252144514221017698 42152065354738011) (.w4 268608072182371390 154751028334108110 115910689885457594 1769477489503350)) (.seq (.w4 257480980850607150 372467202530423094 417079680656805486 176139445993411694) (.w4 348685109840778346 271560691295523150 272827324435468806 209528319936503374)))) (.seq (.seq (.seq (.w4 298445794951767201 117456457181106454 435939324678310834 93524839461229058) (.w4 391639498500017634 363498149708809 38921773226207766 391608175236821302)) (.seq (.w4 205415493229937838 131107585740450726 391322852036906490 155024604793209130) (.w4 137855417257889998 393716222608738490 156578889305893546 208648538623772742))) (.seq (.seq (.w4 403993319194170798 272546433534601338 252420384328978950 212029356550463046) (.w4 176419353354509322 129983565824893830 209915197446097506 209494140375209082)) (.seq (.w4 212028720895041062 416624544442424330 199783120537453214 119561502440363610) (.seq (.w4 393725950880190974 289858635081788074 263959209068933342 162343547191109830) (.w4 156583759710723706 137854927623229022 148550688918671670 271561417018640438)))))) (.seq (.seq (.seq (.seq (.w4 371025254447126410 185568428015162142 280150199601567362 138980827473584294) (.w4 262980832751454278 17392574375370454 31744118731647918 116883607246935066)) (.seq (.w4 10497671272010234 252561753140429482 154147990257861806 101406078775533042) (.w4 124204619556390966 37647529551007158 57491274731160034 141523130455361114))) (.seq (.seq (.w4 271558135747383282 156575405999201286 306602805408632414 262835353627991406) (.w4 105344378881247842 6979142935089810 181064076611355118 161922047445510662)) (.seq (.w4 415673156320170066 352760823244730574 294073501284241202 151367899701512254) (.w4 138700589455839054 420602168079486818 162213259246116390 129412898952518962)))) (.seq (.seq (.seq (.w4 265088416092327690 10492963980910290 93527768585148306 167269719765619866) (.w4 17394653334836306 146447890141583231 123219461432871958 164598950276566138)) (.seq (.w4 172197842792810534 73676326829240414 16960016309618358 57211543510908946) (.w4 378518472479677590 42163786397979702 272827324371108522 162213259246247534))) (.seq (.seq (.w4 261709333392331106 277612785637338702 212302821403860338 185565232637484622) (.w4 423026810290770394 74524002978836145 115619637108344894 422991458705149242)) (.seq (.w4 202738015135145510 38915025099526802 123326811020526766 173605105791077510) (.seq (.w4 161930212328939758 73961052792105366 397517762615117886 255655233353092410) (.w4 37647332135217766 72114672173066 443264425748274698 23573600591096462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10487797282182106 167272176803062282 198236842166392722 252559085956829538) (.w4 272827324435602982 262832643396148814 277753905287339314 289852583279498755)) (.seq (.w4 350229189120827766 155026159861838222 73971167467212622 74382015451301958) (.w4 162348980214640462 262981300888344458 154613984649195915 124062378829220178))) (.seq (.seq (.w4 129694545584262610 38784724261637042 256072089877152770 93098332098728766) (.w4 446389701559914946 87331638328242521 112382644811401286 211612564241454102)) (.seq (.w4 446357918764438574 435663205341270598 73677056576390318 16960016309618358) (.w4 351858925835334 415106967861661398 126457184158686358 105355619046986286)))) (.seq (.seq (.seq (.w4 162348980078053534 274376098251611142 261284058577842278 417083533476175114) (.w4 265228268875489802 446214685798505774 155874475926557118 445965500508475866)) (.seq (.w4 74525166962683569 73715462279989310 397803519537255029 147708518926977958) (.w4 338828430338893530 166431209273756278 153195803422952926 139273112907877838))) (.seq (.seq (.w4 268188360158416738 272827324351852210 277750344715409290 417083533476175114) (.w4 277612785637334026 117450341277441394 93384368111816514 262972332830035766)) (.seq (.w4 133635001995828774 147752482422197854 425814287053164805 425840791278391282) (.seq (.w4 369095241007443525 80435411025600822 74533868264427778 425814106927861862) (.w4 129412254573201454 117459042996392586 252559893474774982 277612721077170278)))))) (.seq (.seq (.seq (.seq (.w4 265227783540907734 445966673051070858 182608177519996961 421728887250583850) (.w4 212029403692207546 262976017994423306 42576494158327507 83387445149632822)) (.seq (.w4 435948223990403522 417083640755720706 263956795221023754 73962212624770682) (.w4 73679612467547322 154886079499148394 336153803854515658 37647331891284038))) (.seq (.seq (.w4 16818141008179490 126456943420706958 257487492020897370 2333866314115506) (.w4 185286351607759670 435942696209817126 261569098471248350 265088416291953934)) (.seq (.w4 10492963980910290 155874475926558610 442694672457183523 163752377834868878) (.seq (.w4 138701075100804558 137715839345297478 146621265229454642 442553166163815373) (.w4 160937791287930982 366280709478915622 442692035291713102 270571680522768370))))) (.seq (.seq (.seq (.w4 129412254470713654 442560828416529002 272827324453564802 262972908693034890) (.w4 212310487919304406 265088416138731086 159821035468299986 127873371303157038)) (.seq (.w4 340527020420204870 442551289267691682 42152065724624407 392554490757452886) (.w4 182185316643965886 136731415702602506 74242544961399190 365851784783924702))) (.seq (.seq (.w4 381893625081695454 352992626287954 270567827858850586 2335695907134614) (.w4 415110682976912182 129412198760647266 445932407826092694 212315229605134634)) (.seq (.w4 198242369789173106 271560691358965462 272968684694346750 160938195020755046) (.seq (.w4 209495776808080278 132789950241740291 267473871071809358 93528494542751810) (.w4 210900372775309666 321528096062773082 171953733914402342 428800174200532889))))))))
def a3 : List (Nat × Nat) := [(1444,142661253556327317679579305),(1488,2676367126305993797712737306472979846823911440),(1199,7068247711092493759754300571656336498246228909578855980374373008999006224),(1503,708118326935390788855261241358),(3170,344400153256752522294228605538528033054736),(2089,2854842514968752954029635293432136815508332560),(1041,654745648230213446761687800424332413526154),(3144,89728021709867732054390973306397401164),(1408,2676371209694396848974298866968269028042448912),(1221,5111677313380975951622580042539024),(3046,348491517697202010534749741917055413633097)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 386262796627947417 117447802805101778 101546854824087494 276340328345309442) (.w4 331690783197699622 363498149720097 38921773226207766 2335695596618050)) (.seq (.w4 205981041982898846 252559412381161034 252420384347987494 435942700523789894) (.w4 428767218994687899 160946961142719698 74382036909368242 276340336935505550))) (.seq (.seq (.w4 447095523649068582 149121537361252585 441009679631847342 171633445440008434) (.w4 125893684419834274 74806650261147958 74100566168635454 162349010279401538)) (.seq (.w4 271562795879182438 171915598937528202 153345496176570787 105344292925017938) (.w4 252559893474782114 393330074955354626 182467440031641633 119146869624504618)))) (.seq (.seq (.seq (.w4 1769477489504290 257480980850607150 10496945334726966 166709192489897686) (.w4 261706992644068242 155880411560746342 272968684694347330 321519703591694438)) (.seq (.w4 171918549542313510 443539174928585039 133635044906438266 185145416712001374) (.w4 321520038595471554 271558367718217218 435942077696908866 156161988463661502))) (.seq (.seq (.w4 36251450643650358 351863083303830 49470745482430330 39206929290172078) (.w4 205552082007437846 423843215100686314 74382036876989006 73961366610579582)) (.seq (.w4 212029313604061234 384284032063443462 72479974824970 252144514231773766) (.seq (.w4 258617338303193990 156156942981214386 164882340902277718 32342132789548466) (.w4 369939262194003201 205548384191425795 32311625383356386 339816754155951790)))))) (.seq (.seq (.seq (.seq (.w4 2323407711315314 63122874878203458 160651845124293334 104511383044172358) (.w4 195420378594478290 272968061923825262 99856394349654118 276340328345309494)) (.seq (.w4 402059527375363622 10626876874762921 398082134238237182 252556638024969478) (.w4 319971629979868158 266209939516624334 93533364794363702 74382036909363554))) (.seq (.seq (.w4 75376862080110346 337282306607486490 59461909119049866 379639445727675522) (.w4 202175284166339242 14012487860563198 49469242189611746 163190102409676162)) (.seq (.w4 129982815452466998 402021413764270690 319979983691258878 74382036909361486) (.w4 95774113605028558 271561417019689046 430281956157364106 205547834074137690)))) (.seq (.seq (.seq (.w4 163196407355617074 114921923999115814 276340328345307606 195425730187042342) (.w4 272968066218799206 112950718635352355 29209409193456130 165157639710645718)) (.seq (.w4 58627470075954942 105351117664618178 148551389184466542 431010845228206754) (.w4 276340311164915170 162348400334151206 72295231590878 252144514231773766))) (.seq (.seq (.w4 59462350391059334 23574411917460610 71148558685762 195420378818226758) (.w4 435942700504521738 97049735207166854 381758333486179322 379639694836170790)) (.seq (.w4 272968053456972726 276340311164914382 160941025450597926 49609979703918646) (.seq (.w4 10639120740231674 121957918142698886 158686463886823930 416947984435589114) (.w4 99857042826529714 160935605074332322 268746422618499082 129975251894741990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276340328345309006 352992859854730 384851642274350462 271557762058881634) (.w4 381724138411336582 384284031968543834 205663893969116170 200101218689428110)) (.seq (.w4 12602561674680245 216953433423419370 217088067764688914 27092613102119378) (.w4 215262852569958802 83112021816574726 398080991885731394 200061975767233126))) (.seq (.seq (.w4 219768277681776866 222301625489102966 223286856629033146 379639694836176962) (.w4 162352420432063414 212449730713687982 159815748314537486 136871938410097098)) (.seq (.w4 493442598116754 49469237910111618 378092767852822754 225397944725213726) (.w4 228212776099059998 231027620358068590 232716521759776286 235812836700658158)))) (.seq (.seq (.seq (.w4 238627668074502718 242568442458479254 244398128442055434 246227732998593994) (.w4 247636190188870510 163334181289138958 319970814040280886 236517670938810966)) (.seq (.w4 235250410643204106 252138346731998830 74523547634575334 395410127679588418) (.w4 271561417095711330 360688302179030922 28922793010463437 251575946461254998))) (.seq (.seq (.w4 25974951032465418 378102899726680078 135462686906192414 271565252633629026) (.w4 435942077696908286 171184240157987734 116896230280211558 268324695290483426)) (.seq (.w4 163196725250699798 156575590726701646 39203085346870010 307594066899014371) (.seq (.w4 103093309135852258 74382036925353806 73961366610579582 69177430028781618) (.w4 119843106322579458 252559893602833126 435939586564234790 167517987291472774)))))) (.seq (.seq (.seq (.seq (.w4 161086410272213598 23716081434830266 39200581132681282 409058215199969866) (.w4 162207658464972798 78611196732445262 271561417019164742 170929813659391882)) (.seq (.w4 252565150271615078 25544483361988174 252136345376587778 163759356330222470) (.w4 39206628689646110 384291999115969710 169347574659488778 62991723532464110))) (.seq (.seq (.w4 408361408290031234 397524325583098398 409058687646241510 305060126044260098) (.w4 402021851881476862 74382036854182198 274093953258823342 435942077696908918)) (.seq (.w4 102222870863877014 83953062251540854 409091883441129586 135041831565201205) (.seq (.w4 135464228768878335 430306939014917463 23997028143802594 416944814548783518) (.w4 435939981808307122 252136688623489934 431755137475090322 59461591001400005))))) (.seq (.seq (.seq (.w4 28921625081218178 4446405861376670 267199036227523566 125471364376895166) (.w4 135039902946757402 135462686668827686 212314250238431586 402024708049277838)) (.seq (.w4 272968053250268170 402057203754152038 349243717449228365 339673495220593770) (.w4 31045967237682838 165160251204507466 435940759242478082 74524294882989506))) (.seq (.seq (.w4 75086720725616706 73961366610577490 271558612593608754 104502539583821706) (.w4 160800275039590010 119278425257577967 163191399557830322 297879048405199966)) (.seq (.w4 82692811500497894 202453301605507282 176419473358656006 209350980417953490) (.seq (.w4 63121719317311590 195988572568880998 74523057852982150 73819069718136898) (.w4 252143479134428846 275357222 0 0))))))))
def a4 : List (Nat × Nat) := [(1253,326703143155635867189839698646640728711184),(2616,2535583477988940301398220256567325),(1208,2698671949741844393139716056043853152342237213),(2906,3371825446691200200643542593684987223213164160149034180654),(959,751386006569021604876021175962562865553504),(2901,139640341018390990719148177),(2856,23295358716172787972983967640298613421179580686352),(2100,179608231647593054302790879695869098248398091447410704)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 295661986178736337 339683807667230385 203447771405027218 82694327660521602) (.w4 158692214997327622 374716576002550954 307593070447893814 379647232633144770)) (.seq (.w4 337850646766359090 252276902275518846 274376098251611142 209350980417950286) (.w4 69174509252456550 319972660872413186 140388202403269446 73959858744920134))) (.seq (.seq (.w4 74663520469714994 212029313518476974 171491844493745162 62955883061779454) (.w4 60870752753484606 163193714478618258 297880435766010994 274091212914894890)) (.seq (.w4 277609727486140022 209350980417951558 72295196733542 124351335752608326) (.w4 131662190316031822 184444911726692406 252559893474778110 40604580037437483)))) (.seq (.seq (.seq (.w4 200622009084477506 295624284950046762 380765594720469718 195982581284678314) (.w4 272968053334289570 352735600136360854 406563986177994018 51863553610556797)) (.seq (.w4 42152074253774790 274094584601182890 272968066341871222 164734812879364307) (.w4 443253958728561050 119140397922462350 201896948815834698 280429876137504034))) (.seq (.seq (.w4 131107585740443450 401878163663556090 155024604793210878 103094417266381006) (.w4 276349275110968782 208786338306132578 183738750474065702 402027761976022818)) (.seq (.w4 162349010274952070 435942077696908286 37342888598377038 335461553894787038) (.seq (.w4 435799927141373630 439747693747318854 108722018406435150 79450708144359478) (.w4 103104007952337818 435940814848329798 69607949075656907 49469242189612814)))))) (.seq (.seq (.seq (.seq (.w4 164885506391475586 72419863603511 51863854024962458 115481326220421430) (.w4 161781228268226202 211190012641351250 163466912853594454 196971909894841342)) (.seq (.w4 264946570565457774 427363181303111098 162351814747295742 159820721942764550) (.w4 103098235611451982 155025390822821058 271561417019164742 427388525810620298))) (.seq (.seq (.w4 427397609518345737 303933930112094889 155030368814572070 75087695682013254) (.w4 74663520469715026 252559893474778798 320505177812708074 386540290246517758)) (.seq (.w4 402022019634507634 276340328345309494 427392275279322662 68193233759831057) (.w4 192328856767637122 156159983937983970 274376102547755606 251998150306771046)))) (.seq (.seq (.seq (.w4 10639120580844534 373881157432841610 63544124958250466 164451770175913986) (.w4 346708316585395574 143627183337581050 371059368181042966 262840563451240894)) (.seq (.w4 74525231121374514 212029313604061250 300973412175289354 271558024038785234) (.w4 196967026483599242 63685497079050342 46382702893007922 430306930139137730))) (.seq (.seq (.w4 23996938255933650 289853803033597670 196971909894835578 435938517220923246) (.w4 74382036925354430 252559893474778798 62981858095566615 206365146165747310)) (.seq (.w4 63129566250217734 384295727405662210 272968684694346762 201197852681344599) (.seq (.w4 162062853683745250 320398274988411186 367262531484327982 435938328080100302) (.w4 74525231119010126 212029313604061250 135464610843008010 37789959150540375))))))) (.seq (.seq (.seq (.seq (.seq (.w4 60025954271299190 368248660261275518 164034746053362778 301258371468561722) (.w4 373456200731136694 201188189230410806 160937464871063306 74524436566060914)) (.seq (.w4 272968646061918274 176419318823982986 100394056685788466 122942234519210666) (.w4 294214251593009254 101544655621523510 346005389435800410 262976284523044294))) (.seq (.seq (.w4 104500009733660374 103340648761856474 373459859765268314 144048476617117462) (.w4 70662002280658 7531038595023106 435799180062688226 159950997046235966)) (.seq (.w4 103092467499599974 74524728542169422 271565819541134858 274235322089545338) (.w4 306605094744961126 262835353627991406 252561753140429098 104500009747025510)))) (.seq (.seq (.seq (.w4 153056297721628830 294224654024641390 135887033871831310 386540998662626674) (.w4 135930533185787030 74534297759590193 277753458807350890 346040724136857190)) (.seq (.w4 446772739542288289 59462785132079654 99864022334611207 163760903280593778) (.w4 182611038098235142 265088416148430374 386543532866346706 135922269929280502))) (.seq (.seq (.w4 400190559409867637 115096067837865514 399906013437953989 108439736037355094) (.w4 400893667048751106 123080223135304878 82969630702505382 252417639855499106)) (.seq (.w4 164887271466933830 10492929617763586 272966837625491958 123111932600327178) (.seq (.w4 51863815305896061 173329544902028418 122796983024686102 163471280787885478) (.w4 291970453115053342 87049454532628542 128988165178198118 23857562025266370)))))) (.seq (.seq (.seq (.seq (.w4 268183541205110626 252417639862972082 277753458569190986 261709337742089474) (.w4 265228268875489802 119841929156697390 161782508303356502 252561753140428866)) (.seq (.w4 115058344951874690 144056615533349786 114746772268717046 99011965219571774) (.w4 135892578748928170 79450708319345930 435946166475754394 96344756049317655))) (.seq (.seq (.w4 326304352959401210 93111148308531510 424821127679379614 148551346116437810) (.w4 407226231223685182 74243623290997594 151367899701513694 124344128710970134)) (.seq (.w4 138560307285133178 420602168262068294 272827324351847974 164878917793290122) (.seq (.w4 277614052625816882 144048476617121070 435946166405630162 94508318290259255) (.w4 102951747066595390 160805515148985202 423869319641371138 178525574901084701))))) (.seq (.seq (.seq (.w4 31455458128768782 37649402055426782 57211526331039746 438619968373458370) (.w4 182608087668691502 164882293637454846 306604325955114898 262835353627991406)) (.seq (.w4 435940024672529130 113372089591705359 292668595783017502 49199290658129782) (.w4 93103138172633090 75649327426113986 73961362335271770 83812320499274038))) (.seq (.seq (.w4 138560307178180046 420602168262068294 162208281358704166 265088416162192690) (.w4 129697616617873106 272966837625490766 115058344934317066 144056615533349786)) (.seq (.w4 114739698457580534 99011965219571774 59465048760848554 135894979408237522) (.seq (.w4 185285299392809882 176427745674597366 10492929617767586 252561753340712850) (.w4 156575607930785559 119840825466490462 126465284499744363 322283114))))))))
def a5 : List (Nat × Nat) := [(2888,25613677186625050351258309224736425992857224906094840670060689),(2100,21270183516043594230225095302496641053),(2856,326704971472899633509855583173025842044944),(2637,174245343505408479130710415187974723903522),(2049,111230030404713347868598320),(3036,23295358716170959655720207364985613944235179089936),(1985,174245509740037590659727346314460172402717),(817,5172603766727446470536579408617614),(2893,862823206418253243486011343248947044196291956654896732211343356444688),(805,57903085188602422752352142068376621287594428821577981104257643569216244367376),(965,190835578792447896650598010873941406959111625473499152),(2458,57903085249269709080792878755941675479699659739264958244563855717586050744336)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162203612628330089 414095435490464098 131383717468242118 381051235982180354) (.w4 162062866503504450 168827087813554382 274231903158611626 99295029019216710)) (.seq (.w4 277614052619125430 179378254938053934 99860955561138066 93524238114694762) (.w4 138699060506594910 163334331601329606 137864411030560078 271561009319708742))) (.seq (.seq (.w4 99338786194133346 342348886227101885 367010240554019966 361629904915336245) (.w4 295065526773428602 2333367945988410 263961193239221178 136869516059806798)) (.seq (.w4 124906803830795214 137856306322540598 138979014990432590 270570095677345654) (.w4 274513425673559494 435940840802950150 261709337757162802 306604325955114898)))) (.seq (.seq (.seq (.w4 129412898938625746 179371125144358666 164882057426183786 71989240799665702) (.w4 161641525982335998 155026108089700634 274376102408294222 367012963560796262)) (.seq (.w4 164313214899786749 445685472867321762 179092021007158269 164323114597953682) (.w4 261292747203750726 42021686634978574 6974157558580230 172755797770313866))) (.seq (.seq (.w4 272966837633097330 67485208398339082 56928316354275878 57209799766901806) (.w4 257480985145705362 445615345886240330 109005451919695866 139862777630888454)) (.seq (.w4 179236842934315693 162062866816631822 252561753140435970 379641434323616858) (.seq (.w4 57209799788925930 36564265878232214 162204862459872113 59475363994243554) (.w4 74524767299633218 161079327529052350 31455457922195462 37649402055426782)))))) (.seq (.seq (.seq (.seq (.w4 57211526331039746 379647232529467262 99295295362904242 346008606404314202) (.w4 164882293637455398 306605094744953750 262835353627991406 272973400531075370)) (.seq (.w4 135472101236612106 447867347454855778 104501096350027946 156578549795326162) (.w4 119137138024713822 24985820114881835 383580026683721574 128990042302517666))) (.seq (.seq (.w4 252561753140428866 400303801621087362 131383837878846018 82833016582377954) (.w4 115480574883208986 263250711088925874 177692046399708494 392880739812182118)) (.seq (.w4 114916366255589430 138557846255503694 420602168262068294 252421062850190886) (.w4 164887271466933834 261709342052130098 306604325955114898 262835353627991406)))) (.seq (.seq (.seq (.w4 93524195038663010 176664223103652342 161074963923146386 425101760701600698) (.w4 124064114055251722 74241282113080510 257483961701566042 114354206851805362)) (.seq (.w4 179373564709114874 252417639862962786 164878917964078666 265088416147116950) (.w4 262840301418782418 135472101236609378 145737909565493014 22277199971429502))) (.seq (.seq (.w4 161641899767435722 137856134478499638 274511569971776370 160797530801774198) (.w4 138278526269362642 103409994476620666 167130837697897461 159387853749030010)) (.seq (.w4 364342151124947534 430305976639629825 414129003761441750 10493311780192750) (.seq (.w4 39203098079991698 166433665717306818 14004529048125442 493562662551562) (.w4 252421011399181918 87337002809730039 160514595199584366 162345599909692274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166004817700132746 451383800349266402 114354270909826714 20618740244882422) (.w4 69596622898529150 56928324777215022 257480817704371802 179937876465232422)) (.seq (.w4 272827324355642458 277753458579935822 265228268875489802 272966837633097006) (.w4 402020584855247882 119843067439812362 427354857481375742 24841165338479795))) (.seq (.seq (.w4 25545965125051834 383580026672710218 163333889291522466 40602836411030534) (.w4 24989895761101171 492604855748550 417358604426346906 71869889587706)) (.seq (.w4 93384282217458818 13022398942482882 164733301024686758 357274902598718058) (.w4 128990265466367530 114914558109748794 420602241093928578 272686586947116582)))) (.seq (.seq (.seq (.w4 176419473613594186 261709342052130098 265228268875489802 272966837633097006) (.w4 402020584855247882 119843067439812362 427354857481375742 124908039954599090)) (.seq (.w4 150099552985222306 114354146740874226 135887519097490766 135930271291088138) (.w4 58196104692958845 60029536034685962 295632226215724326 23997028143802594))) (.seq (.seq (.w4 212302821565076550 58168789950602830 81907228149030 285063797754889602) (.w4 274094584601190726 441397095115595382 177264413560997050 93101295362446142)) (.seq (.w4 71999214810240150 105345538628719190 443257746950132690 432840419644606146) (.seq (.w4 252420972896394762 277750383625051722 252561753140436338 392912904805749214) (.w4 163891173962363077 274099888965358546 163756050304147062 105346329032700311)))))) (.seq (.seq (.seq (.seq (.w4 24959127774890142 23574411917460610 446632251508331474 353778627708634) (.w4 392873696178144858 252424481665523922 261568647660772938 306604325955114898)) (.seq (.w4 262835353627991406 37789959150545823 368240748573958994 58619021495959850) (.w4 34276534325912403 181345762202425706 230042427957254490 231872071096539550))) (.seq (.seq (.w4 234827644216220110 237501738101971494 240316573771045490 243835114062027462) (.w4 246931433298139942 248479610097048438 212310092800793498 265227354035789390)) (.seq (.w4 17381082345020319 180501105554686150 244398239946442614 246512725368179386) (.seq (.w4 280140841907719562 100700192067489094 105347162238689514 252279165824999026) (.w4 243695282807315186 274090208013528654 352761072310225506 73960425764884686))))) (.seq (.seq (.seq (.w4 263958143969726306 224975762326886706 223286848039885034 24282128129401142) (.w4 221316471661861054 218923861343148158 261567101076314178 215546067130718258)) (.seq (.w4 213294190005000162 270715042302728098 272968066181437338 245811550468774030) (.w4 265088416155502210 252420706463719122 394565599779036746 262980832571101006))) (.seq (.seq (.w4 435938504232476198 39197445945068939 443256441330140334 270575528936150930) (.w4 265228268875489802 262976323021118766 131383737966763734 164452281413605246)) (.seq (.w4 119569911688795186 36392741887345718 444379905861158778 147289836888593482) (.seq (.w4 394561725788393118 151367899701512254 24281011422957390 270570095677345638) (.w4 252420972896394694 262973028952120906 137207510 0))))))))
def a6 : List (Nat × Nat) := [(2458,1563334042578183013168995500680472279669235163083551358992),(259,190831285263397354471478343994335546408792065436786714),(842,23295492545144808278994482464662397789513566003338),(1278,23386869885352099176680879132907697361247263998114),(734,323985703604870214426181748552338668372014),(2301,16991696199013338386052511975207209108098852823056),(965,23295358716170959655720201319913609350892147154960),(2100,304923908293886593762400711128189996621853),(2129,2609361433571608598448413473849007705470287883),(3121,631420451991480667427514302609),(2791,12806758903543670257257704632438747408914520929161768287313936),(2260,11751874718873520621669953036219080051706491151693581213999115),(1046,5289090865566551391575583739478775009570644265635079530583595445231576889898704449634655497108237367500325066708729118965771)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 277612785637331033 212302821403860338 156578163502554702 392871552875826782) (.w4 176426710625488662 42152074311536731 75374061597065898 95634488521198646)) (.seq (.w4 124062378829220178 162203363500953042 100699955788024479 294074751003463122) (.w4 105344378858181122 6979142815027126 274234703540191726 261422803219156031))) (.seq (.seq (.w4 138278384518012174 113086748864089942 454767148015881878 299424587853006622) (.w4 435942077696903838 161921844475038306 294074549056899742 135463781910257366)) (.seq (.w4 105344378770492002 138419131662508199 364829673820598618 95607074895366142) (.w4 108828715073080462 123218967558164734 64111434350267514 182890563417084478)))) (.seq (.seq (.seq (.w4 181346711390194830 435937585237527878 261709337741824514 160941648221110570) (.w4 129412898929061454 294108200044662538 2323407711306437 294076417221526326)) (.seq (.w4 182755336202426258 70886311792010 51863510416162826 147286779111873686) (.w4 272966837877414918 277612785637334026 135894034653060466 147322350051864434))) (.seq (.seq (.w4 67487347408053073 166423366359394530 212307885062689418 265088416138731086) (.w4 262840301418782418 177931865536801954 74850558095714 6975055191681946)) (.seq (.w4 131383713431880174 299705908210897878 274513425338544438 265088416100982386) (.seq (.w4 10492963980910290 272966837645946446 129410974675966986 156582496981946914) (.w4 339640197714218762 421018715602618774 161922004539879766 75650418178731934)))))) (.seq (.seq (.seq (.seq (.w4 416946850320943882 99857867369809974 124344128721981262 74524728502063690) (.w4 420602168262078478 272827324351847974 164878917964076938 261709342052130098)) (.seq (.w4 306604325955114898 262835353627991406 135463781910254046 82512806170135866) (.w4 444418754195949974 444381099939662241 203305666834829746 212025980844181802))) (.seq (.seq (.w4 414088615107304458 274234703395356870 173429197956387626 2322931187517082) (.w4 81279638444250046 161922004523097422 113798300403575158 129127072939321750)) (.seq (.w4 83530355898781510 73871405549670 74241282182414346 155164663660480082) (.seq (.w4 379647232625414442 163760147436744902 272827324287751126 261427867060088934) (.w4 277612785637334286 212302821403860338 129412898929057358 427353530547769098))))) (.seq (.seq (.seq (.w4 119139221122002082 93382773622673498 29204328472415375 112945246911009398) (.w4 166282642130504843 161077257475141554 113087616437789802 110832969063273102)) (.seq (.w4 124913667446999718 60882490866601422 432840419751690930 271565819541134858) (.w4 435940840802950150 261287623494537730 272966837867060486 277612785637334026))) (.seq (.seq (.w4 156575367335189874 165335000261398110 395837202033479993 166990074490458098) (.w4 129412254585918422 427353530331769758 427396836501426622 109567487010611385)) (.seq (.w4 352992658395622 160653352701335222 329407630278865430 268183360899063602) (.seq (.w4 321522817442979806 139121277198863218 85500311315876938 74100553331582622) (.w4 212025980704988846 39195714959776778 204605441306728158 200762974328662021))))))) (.seq (.seq (.seq (.seq (.seq (.w4 441009722450714374 267476594104545458 202595271749473974 74523599054115334) (.w4 73819069735438402 31320377039330990 196270021775787778 271562795888226406)) (.seq (.w4 318108091969509258 368243359933469230 384284908291294382 252559412381161182) (.w4 202640102775004738 394567717062910445 435939148650973794 74382036909366574))) (.seq (.seq (.w4 276340336935505550 305654347851963942 2323408028378553 200766929898647614) (.w4 163196115318549030 437631361347165926 346711842852904738 252415874702717378)) (.seq (.w4 114915305550582350 74382036925353766 347834989610209138 276340319755111930) (.seq (.w4 427216976349565446 63121543083134266 196270021775787950 321523109757919726) (.w4 427251537790967334 448190117495645565 274095018522251806 74525231125175926))))) (.seq (.seq (.seq (.w4 74242867279628354 63125718029502522 271562795988221954 200738786232309642) (.w4 441014326655657338 391328749248127514 72295434889334 210056884329581882)) (.seq (.w4 162349010306667978 159820721944206958 402024660878168982 74523204164068274) (.w4 212029313604061250 119850531081395210 321522817538920966 156578163311582758))) (.seq (.seq (.w4 67207148180385203 39196677192617354 272543285486359274 391290602385775626) (.w4 411591966731873066 168397646970562062 131107585603343118 74241308026932730)) (.seq (.w4 74382023965608006 435939324679233198 321527060966609814 252559893474783090) (.seq (.w4 82545172199151231 123360585471432338 124064114055259954 73959871638735642) (.w4 154049411068266574 252559893373066790 156578476797800550 104501242355584634)))))) (.seq (.seq (.seq (.seq (.w4 37930481883843355 51863179684553642 39195710902174890 155034748410496890) (.w4 74241299433459150 151266186319957062 261709337600529449 42011706190367787)) (.seq (.w4 99998974221814826 280853931188883926 162349809147649834 212029313646137934) (.w4 252561753140436334 184580070129603474 119843539796176998 402200874706865050))) (.seq (.seq (.w4 408633816527473509 77619729289390086 94367043691293910 126032686486850370) (.w4 267475984187592186 179655061147561126 162207662845792774 130398061358944846)) (.seq (.w4 166716858789988962 163757775775833666 42162115657926518 212308069645626534) (.seq (.w4 272543525881847374 263955639868107943 350095241977080782 83530355898781510) (.w4 154602388079183974 156578477052727578 104501220880748154 97715573233229610))))) (.seq (.seq (.seq (.w4 123359370039332910 337282280828767366 81316527919399618 378092845224632445) (.w4 143806854756238710 81281184498658433 23859391585387222 10490322575891462)) (.seq (.w4 252561753140428866 81319401267594370 184864096241265961 293088016403469114) (.w4 63402666186448902 257480817694801930 163469073476823590 2323407711313710))) (.seq (.seq (.w4 280990957902304206 272827324351848746 271562795787948546 261427867060082570) (.w4 184723333159787790 435940003117338978 252561753140429098 166709037579963706)) (.seq (.w4 153055520336748098 99017316461776378 179660520202768554 252559893373066818) (.seq (.w4 161785729602755850 74805773163924794 212029313712729674 411906298171169802) (.w4 383580786869207765 261588634 0 0))))))))
def a7 : List (Nat × Nat) := [(866,20771499891299480206186389138571501579),(679,348486532767652222323994878418652526444640),(2592,940872213290302517753667821597),(3157,40926506342790191089977233827746214524369820024848),(870,194192037348808156834631102666208787349693382278941568948614275088),(1263,5753837293106650187861973233234762224044859421),(803,42540346742248737934981937932306382944),(3036,2843671718282587848598657387684766765459677200),(2171,5172613679919831469836510570881097),(2924,5172571584216098123744823320133705),(1439,2843671715955810086419038622346362173452951568),(778,1084509830952813754072743657526),(2857,12806550469931345542586004372444067637227234278608050569060368),(1021,699656770387918102965884682676845754400779),(2122,12806758890074288346098798010497974318972831780310860540649488),(2926,347125402975422675597489294810694940762185),(1995,128717099442746578344254075618525907687074621967925259)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 28921624761802541 417088116128940702 184730226613621214 184583695100351106) (.w4 272545853916911230 176419318994771534 165167182202383522 315468958153250154)) (.seq (.w4 197389483908336226 276349382301260790 435942077696908838 62278435908855994) (.w4 46385112431537958 416095330332902850 95915980767564190 74251852329330482))) (.seq (.seq (.w4 137574041023876574 67344677109698206 74524750083457718 420602168262068278) (.w4 272827324453560482 277756628346409550 10490331162680582 129415828115756946)) (.seq (.w4 39208694341110370 451393008746173526 37649402020430410 2323983181873154) (.w4 178949299192530514 163760710291233942 164882293637459506 212302821323513198)))) (.seq (.seq (.seq (.w4 93524010469760590 183171037648852126 67207148180385331 180356378013011338) (.w4 212308091120463410 416130956966305358 80296713326581 68622885133423158)) (.seq (.w4 371197081943082870 164879007899129002 252561753140436334 58622552342467742) (.w4 279859614961337474 181204324801130870 95918059471441106 124917348165560118))) (.seq (.seq (.w4 103093717181206734 124062404607938374 270570078437838710 271561954212519366) (.w4 164878917812165638 261569098567982386 272966837870206222 93524010398981130)) (.seq (.w4 79451249647490206 180358718583147418 357553537531486982 173754025485734838) (.seq (.w4 288450426807452494 83531957887903670 63402665968863334 40602776196810822) (.w4 51863510458895218 438619345530065310 413710468135459990 118857617284468730)))))) (.seq (.seq (.seq (.seq (.w4 162346196892453786 162208328622349318 129413508837874994 167420546232814178) (.w4 399030773490983686 299702407808090114 162071903180891518 420323695292391190)) (.seq (.w4 353183095800270038 99857867294577630 75648949182205122 24279074727464390) (.w4 270570078437838694 271561954212519366 274094584601189378 262973028697185910))) (.seq (.seq (.w4 261709342052133050 176563509428559214 435940037477076574 417080458186789526) (.w4 173718773369609226 122236068885763966 114633345346506030 101263717464475710)) (.seq (.w4 115628476384218922 163894266312985522 274091299030771066 10492921027567222) (.w4 185705970144843666 252566151139897446 82551082144935411 83672227264147114)))) (.seq (.seq (.seq (.w4 374716657339140202 77619939718664118 93524010385609178 40604580037437851) (.w4 178948435877756994 63403027016001946 257480980850606562 416095192951231022)) (.seq (.w4 185708504077238570 252420392977897362 176427745568824906 416137837666707650) (.w4 410747279753940017 412995308554748934 67349135358885898 451145669067866806))) (.seq (.seq (.w4 163193693002344998 366840288811883974 435940793391320698 272966356944879914) (.w4 75648669950609742 110694280235386934 125900298415310934 185148599168731198)) (.seq (.w4 252559893373066790 451177520691217498 31038747397662725 438613422872141574) (.seq (.w4 451142181660863282 367118688513624986 172064883371608674 379920852021478266) (.w4 74523599244694994 73819069735438402 212029313519132334 31357592927280138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 375852938504246861 206111007476483246 210476893305639358 80434032408342630) (.w4 185148599168993350 252559893474778690 438749650749522811 58617234804778354)) (.seq (.w4 329407677357035990 287042291712862206 384284032174201862 25546106915724878) (.w4 366838261673820162 139121277198863218 185148599169517654 252559893474778690))) (.seq (.seq (.w4 200878574408371098 263958199944161206 163760624400674994 276344249916530098) (.w4 93527768528395814 72295443011422 272543796412623406 59462350448601274)) (.seq (.w4 23574411917460610 160944788035933774 83811628918581246 74379764812677846) (.w4 276349786147720826 185145416712001374 427360578565123634 272546433503800482)))) (.seq (.seq (.seq (.w4 435942077696908878 93532556310057406 174731379407392366 252139497684145414) (.w4 409524210638329738 446214020243990833 437917358865159463 74524406435098290)) (.seq (.w4 137997314322008142 133633099526508362 190493531444154122 271565480233873354) (.w4 381727750478830590 188945019627831618 105354734277045298 408360927457907950))) (.seq (.seq (.w4 267193916366326550 266072345818368070 384848932166114682 93531788677685522) (.w4 174730370070417006 167694500725200082 252136164886258566 435942077696908878)) (.seq (.w4 190212443196658335 23586243653644390 188809109707232546 164038547363402994) (.seq (.w4 384296539024985414 289858635127528782 414695050554716382 156574589788430830) (.w4 155024652106667294 74522757167517518 276351314871519282 272968736150068774)))))) (.seq (.seq (.seq (.seq (.w4 129702899415848842 159819914391007178 118581892447310742 34097276384779630) (.w4 34270727640645642 172474902258057430 131383464199787354 175301957464043834)) (.seq (.w4 420315028098975846 74243622936974174 137856989225748534 299704130143193422) (.w4 138560290032781178 268183541292927046 162208281358708402 306600576439361238))) (.seq (.seq (.w4 262835353627991406 23998595896512866 175010685442000046 159819914388385894) (.w4 212307829101501990 105344378943643214 255942690152099786 351949331431514)) (.seq (.w4 163759653615502938 252136117460996798 272827942911024130 277612785637331458) (.w4 417078400991567218 118576649000649386 164887104171742062 11337655100845430)))) (.seq (.seq (.seq (.w4 252561753140433762 72295348474559 174023096559677382 174585586635969214) (.w4 272966837878857326 277612785637334026 118576649206177138 164887104171742062)) (.seq (.w4 168858088942546294 439315864643382961 343869593583431242 46375053318752222) (.w4 272827324257346850 343938934767296110 122525845718766413 115483164529070938))) (.seq (.seq (.w4 394561725623112186 131664118753987758 114775207837894982 25827594777339258) (.w4 356570476381962 270569567407123442 23575344243481750 161781378942571346)) (.seq (.w4 93523679684268734 175157160990281482 265087153380856686 129702852179598606) (.seq (.w4 167696738471718858 277613172280201806 272827324453559306 435942743474642510) (.w4 189895174855004606 189226889746915822 272546433495671730 167731609263741950))))))))
def a8 : List (Nat × Nat) := [(2241,23203646898819743532658369170430651553289464946704),(2662,348488194363471898452721680894911056707600),(1253,39880754779740706444027170299620597776),(2909,2843626798683376527496643928633797391662940176),(1351,4543772320357664025369433493544988),(842,23295492545144808278994478837405296573163892719632),(2962,347125402995705085201140960724994982289546),(2443,2535583484941518205829745782046731),(1191,2843671715955810086412993550445366465257504784)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 167729285894967965 189789861364438297 176419559284479206 403394211048529474) (.w4 343202073138368854 277753905219177014 139123738230590926 74945004003463266)) (.seq (.w4 452121442710915454 74523646221683546 212029313604061250 160936507081694218) (.w4 162213259351231822 93532437318772251 343200174512869130 162213259351231386))) (.seq (.seq (.w4 252559893474778798 170937063574775323 435942064867452442 145746151597122438) (.w4 93522485891501822 384992177673277038 452827900493894762 119842882864484870)) (.seq (.w4 435946183622336214 136315060810387970 162353399798246130 435946183622331726) (.w4 155026550421918210 271561417019164742 385668610435389322 271565690802350442)))) (.seq (.seq (.seq (.w4 211327205766967398 441857153830292778 435946183638064678 287565492912722434) (.w4 92255861395889466 385695865109417738 416379837311429354 387102119020147270)) (.seq (.w4 452863003511165846 135743723583646025 208367458748926526 162349010274948414) (.w4 119845678850841598 191372750146972410 386819261014683773 276350619086820110))) (.seq (.seq (.w4 212025980705906214 162213259351235594 412858787938538814 191340640925717630) (.w4 387103416219939398 452863003511165846 131106447576736177 131664118769453598)) (.seq (.w4 73959824385575238 276349815927933002 92257561892294254 191479741843051274) (.seq (.w4 252136164886258566 435946183723390858 350653114406375938 271561417346720518) (.w4 426129125435316106 263534887911894705 91140135951206470 93524199310428706)))))) (.seq (.seq (.seq (.seq (.w4 185708225041600094 79881527898742022 352625802566641858 387106169237610022) (.w4 452827819139077014 172054386681753423 272543993992516750 435946183638064126)) (.seq (.w4 175583259359678978 426094082962827450 160947137170056998 162213259155024634) (.w4 445513038599984023 269736782031688278 452122302054470190 119842367330912466))) (.seq (.seq (.w4 124350047230955998 99856754924915022 75648669950611766 95776364167759926) (.w4 271561417019689046 63123591998543754 209184830949359618 435942064765741006)) (.seq (.w4 22171087301027791 300545720432923090 358530566477522298 391747744683330778) (.seq (.w4 158695242926992834 360861020520498 307583526952312186 163185468027644178) (.w4 23574412272280866 63134501168425910 380765276911239818 195420378647046826))))) (.seq (.seq (.seq (.w4 272827324435471994 435942743474642510 319971556859908610 89731034503646670) (.w4 74382036875545162 73819069764146070 252559893474778798 267202187474080262)) (.seq (.w4 208929579735657438 319972063923341898 252559893474778798 72000211431888691) (.w4 39064692662273950 352207940715219858 162207658588310862 74382036896785286))) (.seq (.seq (.w4 435939586504986978 252565150284580482 163196703485009486 171390771038196398) (.w4 169671057422625561 170222509719884550 279295055693545482 378102900057775866)) (.seq (.w4 52708162990975966 163189178657997526 395413718122438058 92969225371855430) (.seq (.w4 168256888007364362 271561417144472314 252559893476088830 176419314444873830) (.w4 154744653581230982 111820635455164714 164035081146273870 288446428078740542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 383299432166140798 159671630724148814 156576071629083070 178257332834470498) (.w4 252136164991906342 168288782307230174 127441736610295125 124485330028922958)) (.seq (.w4 115768844530421194 119840825486152194 401632032000380926 123361126709136837) (.w4 162204437232029978 396811249299000775 381758080210634614 181482273643507654))) (.seq (.seq (.w4 182326139902692806 119842367330921622 272827324357350382 212307876484289026) (.w4 135464610928336462 59474892662573666 162352442121589706 252136826125358194)) (.seq (.w4 179476090855293406 11341065325849750 176146270509138246 178251736575055762) (.w4 168294546285998630 74811726931895729 163748083107037238 39055763668403250)))) (.seq (.seq (.seq (.w4 79458568035566242 212029313458311166 212307876582466438 135464610928336462) (.w4 435939981642501742 252136165054026698 39055762567172686 148130382573572598)) (.seq (.w4 155308021140754714 89581702772362710 115760220126513662 1341849012606014) (.w4 57209799788920882 28922380878025270 400755476344546594 14707520890543214))) (.seq (.seq (.w4 27938322044889686 274094584601189926 212307876486651510 178246883243007566) (.w4 173036976165302822 184016463071874190 162352441821957898 261287125204668770)) (.seq (.w4 400715049103994982 50600605308223910 257480650200393262 49330042352380410) (.seq (.w4 184158454526312454 261287473160849406 212307876582464774 135464610928336462) (.w4 178257332834471534 252136826215019046 137676898032626366 403146716627931390)))))) (.seq (.seq (.seq (.seq (.w4 353053592788373214 179513709477702806 163758562523154510 137015802684837714) (.w4 14707074127693398 272827324453552346 252561753140433806 184309525864846446)) (.seq (.w4 384991365885395366 183878306813514246 435939754165476618 56893365011684350) (.w4 337566723521710046 274094584601191982 353043143433494134 127446246302752878))) (.seq (.seq (.w4 162348980050136550 14749946506321246 102953263455472473 74241338025249430) (.w4 104500009986884002 162205433671913470 129975204547993302 252144514221017698)) (.seq (.w4 110807844621857318 154040529076686302 181484639945690218 173045544882606646) (.seq (.w4 355294742906634 7672390044423282 343892935726406806 14853429655187022) (.w4 93533845875659438 184019044301868654 183878903885540030 261287129571859726))))) (.seq (.seq (.seq (.w4 252136164868560690 435942700523789318 124907902322971542 111820635442188610) (.w4 261709337667768398 124627265827811879 182610424114128010 256072498162766766)) (.seq (.w4 162201254918685450 293625433972216250 74244597910932698 109709860880329598) (.w4 119560978260374054 385837483307111470 261284019923126858 388267532735421706))) (.seq (.seq (.w4 358963980084383569 386539461116496466 37648134999714586 126457016301715938) (.w4 270572861574284890 28931855346769046 417076266505020974 435942696209813982)) (.seq (.w4 212310526589079998 265088416138731086 20098297561161426 23727398689510005) (.seq (.w4 163753009216294990 420602945774489882 74523233937723710 138138051810363478) (.w4 358954621349072714 388264612040346194 0 0))))))))
def a9 : List (Nat × Nat) := [(1193,5172527017769778078762305994342416),(2958,42373341332045902099791593798325485584),(842,2843626800677847285775252028913525831112048656),(1359,631411687242394959467971330064),(2748,631411686836426969461819686928),(1361,5152242128960357973357829950783504),(1253,594269555505226648509907279888),(2270,777464128104366579399000408090),(105,348491185126499553621308518974030114619488),(2398,2596457948735790311300177124933643),(2853,42373341329570022021270390991202361390),(1484,347127895298194706037401535703421529874448),(142,12806556599913508738525688280318851431854378245602525520846864),(2758,17500133695239987132357490944607047350089747680990645223542635803282558531804824553966872149765521419)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 271564780270850701 261568595960082534 252561753140436238 265228268875489802) (.w4 163761198851792174 407224646294504618 420175184006419502 179797800090677618)) (.seq (.w4 71999073047358166 435940840801768022 212310483624071682 265088416138731086) (.w4 20063113189072594 446773216284815731 161923464832428582 293660243833852462))) (.seq (.seq (.w4 74523233937731250 324332095350966334 77478815934911478 261287172684062246) (.w4 265088416147250442 164881988706705106 400051380087260826 117028300519715226)) (.seq (.w4 293661068235837998 89582914028646066 137854635509221446 144056667127222102) (.w4 135462669702204750 324341338197135714 271554798423978354 261568595960082534)))) (.seq (.seq (.seq (.w4 185246332307840270 261568595870690006 360783495915278987 420596503080012582) (.w4 101685156844735106 89863624426195014 117307911696101742 77478815934911442)) (.seq (.w4 212025980704984678 262972947347741706 89556316468878594 358961699449278718) (.w4 396117457502538322 445266211129602150 129412254535329957 261292451152859794))) (.seq (.seq (.w4 385837486507793674 445223656785916190 271560957631992458 167026590348947558) (.w4 320965382232548729 375988251458475486 129694326509478042 92688952967497882)) (.seq (.w4 276340328345307470 162348400334151206 293697257731595566 267761286117663269) (.seq (.w4 425985218270670470 288021896657180529 307443579644217342 320965275018928322) (.w4 430594585769481694 277753810876444490 155026700798463670 73962083598665830)))))) (.seq (.seq (.seq (.seq (.w4 436367704535664690 262976017994549582 129700545711386726 74524707168913994) (.w4 212029313604061250 316984970821049354 288873541212507450 114919866758405670)) (.seq (.w4 506017023232470 378097183125210198 371063774851838354 435936185077795286) (.w4 77478725626040762 358815889554354290 137857753671863910 271561417019164742))) (.seq (.seq (.w4 160806197874988938 196827818113933467 436503188316467302 201014188296055090) (.w4 293654638936139382 129692424089572826 137854927661379686 276340328345309494)) (.seq (.w4 358853118450277926 358822022776170457 276340328345309006 212029313541280394) (.seq (.w4 159812802174983178 383309284964341555 265371115097890214 389641905004945194) (.w4 156583016513742350 272543384069542674 176419314699804238 155026550427427762))))) (.seq (.seq (.seq (.w4 74805975892166726 74242867279628362 162348980214630458 168435610275878794) (.w4 363183712699621341 200765607403924426 101546970894769730 74525231065532918)) (.seq (.w4 74945004043831362 276340319755111930 321524118741392690 200804919027244582) (.w4 163753108254039973 104510966341775606 274376098147405134 92684069319542854))) (.seq (.seq (.w4 196270021775787778 321523109757919726 438510536859393574 162065503562182597) (.w4 165160448780087746 23583831047213598 364440609068885550 200766934194401454)) (.seq (.w4 384295306218505986 446918313283753810 262835284806803950 176427745568824898) (.seq (.w4 74382036925359026 74100553331582622 212025980704988846 71997525855935498) (.w4 72030739990129322 142399346646257613 278319148819361377 119841160726391962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 391467691216410218 449033842378870734 367549104323103330 208367810936248102) (.w4 125900298502350970 142782801318186466 124344309099598082 74522757158603590)) (.seq (.w4 276340328344651834 435942064765738562 271562795798696450 337951034150557578) (.w4 184870659050243038 307450533122872234 417076429673007418 182471636528464546))) (.seq (.seq (.w4 419049460389327038 261424761808294862 262973634390726546 124627407552973138) (.w4 90003915312925770 130682847775762078 128286118402000950 137715805233678490)) (.seq (.w4 130398061195757630 126179651869810482 133782456770562126 183746094880983650) (.w4 166711528807275518 162348400334151234 105351704966438246 124626896486083490)))) (.seq (.seq (.seq (.w4 89863633016129622 130396137091574206 261566255129105026 271559359817391362) (.w4 252559893456690754 159812801920053350 412154680608855859 440018465467740826)) (.seq (.w4 435939277290015666 92678000610185730 73819069772271226 74382036864536014) (.w4 252559893474778798 202876278886141191 355423763245710 171912351769755970))) (.seq (.seq (.w4 378102900034049762 287039087931108982 74528662753054542 384287794389921198) (.w4 196546325808094894 321521163904160538 272968053352898086 159679984435533706)) (.seq (.w4 439852393087701910 251855621843915350 367260662997916610 367127355914268786) (.seq (.w4 208929678547560634 74382036859039150 252559893474778798 327122725741726282) (.w4 431582797608193794 438614475023002710 62566513104192334 297875934562555514)))))) (.seq (.seq (.seq (.seq (.w4 83817547609608710 131662190316031822 271561417018640438 252565150382888842) (.w4 63127160936537678 252137191485145090 133076681094701958 396956492127346042)) (.seq (.w4 271566601273415238 411452423491755006 371032822108588618 252137599336257402) (.w4 172344377295614054 172375933456814786 129981956432408693 211460913240289674))) (.seq (.seq (.w4 73960649033190882 276340328344651846 252559893373066790 446255947734127510) (.w4 23574815678607301 422147600489059414 269169472505843638 83953427508436442)) (.seq (.w4 74804266494799946 89863633029768658 133773819696458174 185708504077250846) (.seq (.w4 261568608797791354 208937358215945474 272968053351980042 413246827300335718) (.w4 129691960025222042 184442145854917162 212028720894120842 162213259351235594))))) (.seq (.seq (.seq (.w4 432427707966065563 387103373269347478 261568595866234982 92255861278682263) (.w4 129412203054960394 401599506271113822 252139188387646798 104537719831735034)) (.seq (.w4 307559304550748837 319972523414069882 416378312648106198 74523057865558558) (.w4 271556173052184642 176422149169683454 162213259185302266 184589815428320155))) (.seq (.seq (.w4 191619929764076850 272544522439560090 208964936191382022 358391551111800625) (.w4 350123344146672930 162346896978552245 173144931320534922 117173444659457266)) (.seq (.w4 182479629272688170 284091468790829334 70787583910018 264094217231077166) (.seq (.w4 174871773300333902 422295660807138246 350089985159671374 280712905757365126) (.w4 125759561116360658 76352658067097846 266963730 0))))))))
def a10 : List (Nat × Nat) := [(2814,347122412192120030001898713423876995776528),(3163,347122412192120030001898713406834565546000),(1366,329430553782604176976225229681516578676780),(511,309521584033755006956315451426),(1011,18152677162748600746156),(1502,628941247440553308810732519497),(1224,5152244595470671227366038053658640),(2958,5172527014444088304614319547727888),(1484,72542670349742618886873104),(2487,1718904778857123250224939993218023227477770759871427641143511464681610),(613,1168733879822563010390130761801),(2036,15691822444080151605933318596901279628959076533205398952817157271095535664773672706323439000313203490436168286814007197522639294228200814346763688667048212101685252)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151508585725894609 131101001358315594 74242836959792594 145315908595681358) (.w4 93523297683321166 185145253467065974 184582823255544722 272546227427417454)) (.seq (.w4 435942700504519174 321521168179597826 184620107866381862 272963213036301121) (.w4 74524939232292966 212029313604061250 392344908301671434 122383128543043549))) (.seq (.seq (.w4 172062040237221714 321523109498792846 74525231126089550 74945004043831362) (.w4 347834981020012174 276340319755111930 252559893373066790 171604799007563054)) (.seq (.w4 272548761407795342 170760373985423462 347843828777036566 276340328345309006) (.w4 272546433638929534 252559893456687622 395376602283323494 372607759695293130)))) (.seq (.seq (.seq (.w4 321521168432697730 271561417018640438 430281058509199242 162062853722408022) (.w4 205589980954957234 147987992402792529 83812969070267826 73959858744920134)) (.seq (.w4 74945004051695666 2334904347497026 147990350322275590 49756975077077606) (.w4 57497429419295390 269160865478685234 76487077600730 209215615981400022))) (.seq (.seq (.w4 156434093089040966 106049668532481594 170932068553404902 252420380097194334) (.w4 435942700523789894 277753905286812218 142782620881200050 139121277198864694)) (.seq (.w4 271561417019689046 190182903375009674 201049796783452422 119140479566557406) (.seq (.w4 303928269168643406 438199748832079742 386541965055037790 145454752021164134) (.w4 276340328345309494 262975704508210726 208934613663288930 438196879778295679)))))) (.seq (.seq (.seq (.seq (.w4 262981051936609058 74382036925360478 252559893474778798 321521168179605606) (.w4 137011679686207839 366279761197866302 212029313458441550 157700309625543690)) (.seq (.w4 80435681641697258 137398635675717202 274375767530350958 366242164029599846) (.w4 212029313707217342 299535738724359178 388660071155567014 104647353059581258))) (.seq (.seq (.w4 263259919817707998 73961568184373530 137854824537985062 420602168079486818) (.w4 162213259141914150 262976473368433210 135464207113064034 373456630170553683)) (.seq (.w4 162202410023456806 140952728614539834 166000591493569851 318009422526884602) (.w4 162213259405110074 252561753140433466 352700698136962 306601615816328794)))) (.seq (.seq (.seq (.w4 264524203488255342 327966600986828362 161358870004436258 36241185651626614) (.w4 160793304184333178 166321631587537410 323910179495022001 102673072673730494)) (.seq (.w4 154042208515330706 119848578131890782 366274225150823326 118434404035922166) (.w4 145315908529622494 212029313494626186 143345944659431938 164178597689102090))) (.seq (.seq (.w4 272966837976891726 37659409425177610 493562662551562 306601615816328798) (.w4 95498089127026386 265223458510407750 261427871358066030 263291032519125342)) (.seq (.w4 428205621632766573 166430114034033486 163752369481393654 272827324454473042) (.seq (.w4 261424894850445414 252561753140436238 265228268875489802 143345085754318174) (.w4 166467076331214642 389361658328197289 145173178227568306 155024600498374726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 271558062724419898 208928755225793026 393964494450659082 430305981276826214) (.w4 162208242491273654 379639725072912954 37654985708083090 61714348595150898)) (.seq (.w4 306604476078030858 265229608916950382 252421011506404702 160238927115103607) (.w4 20900197922701982 182893762776609442 211604090214877278 274520967407014946))) (.seq (.seq (.w4 11483589594259062 252561753140439590 261287129687723306 101409677881708962) (.w4 352361399781438 56928316208514650 265088416056024214 252421011406397138)) (.seq (.w4 145172976387828770 140957530378670590 82545172147409402 84235340665527630) (.w4 145595214607230718 264520135966396170 124768733475580254 420607433775844830)))) (.seq (.seq (.seq (.w4 262981301044709446 321519166718811686 166424934180524602 180215468545184611) (.w4 82545172155536226 351502595625786702 84236104930765858 124906777990334674)) (.seq (.w4 145175162699710790 140962044631519282 75931901891252782 106057472197987626) (.w4 135464911732410978 435942687637704682 212310483624071738 265088416138731086))) (.seq (.seq (.w4 372610573058776786 157706167675591986 393577945102128946 23719212553798538) (.w4 136732060210758738 178952559265262870 162353386971138258 93524014788188042)) (.seq (.w4 84242972577827482 145595214607223678 257480980850607150 277612785637331502) (.seq (.w4 252421011405741426 128010712294293802 138847924071237694 91418604545052582) (.w4 157709805528092126 420455521038438370 164178567550808166 272966837866929414)))))) (.seq (.seq (.seq (.seq (.w4 393582755433389066 390337251464250450 23999463393014198 272548581057958998) (.w4 31455616800064558 57209799811335862 21464204288524874 272827478872621062)) (.seq (.w4 272966837633096710 60489643107495502 211604231948538697 272548581186679458) (.w4 57209799780008418 257480976555508322 212302821394161226 252558927242665550))) (.seq (.seq (.w4 111825493288850359 177545287254742074 374726411307385502 175996255888148150) (.w4 91418965451543422 74242837010124250 143073106738614322 420604375775776678)) (.seq (.w4 95493759675207774 420456100566075462 271557796447457942 208929811693908070) (.w4 261709337742089942 306604325955114898 265229608916950382 157739565567647070)))) (.seq (.seq (.seq (.w4 296608021352747949 293097551352107838 185567319804685910 14004168264198550) (.w4 636821359636774 124905240324538378 178527249936484414 379647232616501298)) (.seq (.w4 126456935107473606 252420384347066926 164175230370389574 265088416147250442) (.w4 106053770113785554 161782654293053790 386958044356742458 272966838029332750))) (.seq (.seq (.w4 400896024170961930 280008153186241110 239049936377420458 242286829891033710) (.w4 244116374291683910 245382973033355810 246931033866836474 258752944234502602)) (.seq (.w4 1908222124300714 247353151614032282 238768714793158018 281270843709663830) (.seq (.w4 68617095665092034 226378206598732082 342069352600379498 337284239333988602) (.w4 69179311135597614 77191407272662 115511532873658270 0))))))))
def a11 : List (Nat × Nat) := [(2787,4888617849764974737802413902798921),(2284,62266800883018270901870608),(2647,58336648199080562053947408),(2602,120294539248255567875612736),(852,209814637829630001748701322010991014130521055727960296546777415753),(2909,859427704951723771999921520578449113693681129238153896409633457831950),(1120,557134982247849238318214094864),(3145,1563325810761543433846134190577795139154568045971544334365),(820,2181689208146171958439057554671496719295118610088417967478813728476421680234080659457602525201517541477106097631517688025883454702056804191759204356288884690656622692651176250792019041149731233472551372880933689424951214091)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 264093967873288853 146302067403985458 185575957070548638 114916598183823414) (.w4 24282244139649358 270581030604443490 222871323022007750 220612767039690930)) (.seq (.w4 218501631697688686 162348980105969962 216390517831310962 213857157138946030) (.w4 212449730713687982 164176750732713486 277752870259071574 212310487919304266))) (.seq (.seq (.w4 247635309710351950 277612785637333134 262975403909389682 274090212308491270) (.w4 143345905844820674 386965431940223454 435940037500940558 329116882197584579)) (.seq (.w4 92686611978718666 435940037614441326 74525497670277827 185563570663665606) (.w4 92687724339600714 164178567712944266 265228268875489802 386539465530219870)))) (.seq (.seq (.seq (.w4 180896200444031078 38778587964976630 409489640384172538 163752369521626506) (.w4 164178567407414962 265228268875489802 156432954809720158 175019795055316970)) (.seq (.w4 441857153743401098 252561753140429482 185714912236999750 372615804276515762) (.w4 441569531947225474 145465773052990418 437206348759369798 241018521550914734))) (.seq (.seq (.w4 252561753140433466 265228268875489802 208929575418404190 185714912424045302) (.w4 435939182990928222 416517478393879235 51018858194217330 118434404035920270)) (.seq (.w4 124909509520195602 67485371624130622 145315908778001858 163761517745085590) (.seq (.w4 272543177790795062 162208281377577990 252561753140433466 265228268875489802) (.w4 156432954685463902 119851455744774122 182618687436163282 173295461247823974)))))) (.seq (.seq (.seq (.seq (.w4 445504946824752370 57210762133438474 76352658067098278 124916106829434330) (.w4 38914639368098350 178537304813797442 159679108210700846 162208281358704166)) (.seq (.w4 261709342052127290 265228268875489802 106049651238051166 119844347347013982) (.w4 11336723111545042 252561753140433990 185714912424045302 435939182990928222))) (.seq (.seq (.w4 77484038668457031 129553868517476938 185567379991474311 145465906306289686) (.w4 182619937173605570 79459650360508714 143352941126947830 185716600033448286)) (.seq (.w4 271556937445878506 321521168179605606 372608979622632714 292070286529207886) (.w4 179523128660008438 161501286693908863 320260067162925854 145453051081200550)))) (.seq (.seq (.seq (.w4 74520510821773986 57211530648028334 257489669738925546 267195119205686974) (.w4 277753759298428482 265088416157734802 147145178228530898 445798722650968362)) (.seq (.w4 73960687722892874 252558433031758970 143354289815360386 264521738064170602) (.w4 435939981798871558 321913901144808714 203296158865625550 456061577084469258))) (.seq (.seq (.w4 162349010261845494 264524435393027070 272966837645684302 1311647617981450) (.w4 82552426230389946 271559187942282150 252561753140436318 183878483139562082)) (.seq (.w4 28077182848807014 181481959783572367 345303076405318670 37657051605835658) (.seq (.w4 261709333356417538 435939981642502494 24000696367909830 272966837858145342) (.w4 64530231432027146 184305780542474274 178256052925705410 1899997042782182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70383840987178 271554094385529906 183881510976295426 89592139623641190) (.w4 272966837645672770 252136774557965322 28502423196960811 203300840454432134)) (.seq (.w4 123500906387018226 46375070508323322 320248165536049658 11330100143793086) (.w4 162208242638725430 265088416157734802 160936356870692562 127300986380168782))) (.seq (.seq (.w4 252563449523669866 264529267289297794 268464947636542726 108863542017072594) (.w4 76353895056607294 145878218555066714 137012929572048554 327289472383651666)) (.seq (.w4 106050072268582890 208929575440552506 93529873036676874 157701967228119742) (.w4 84274265933688934 119145126872686725 124767994770032986 74242836960579318)))) (.seq (.seq (.seq (.w4 327289463859908650 73962268520951786 129833187112330362 384992173385649930) (.w4 264520922046469226 208929811842279774 208973289731592710 221740496426179465)) (.seq (.w4 222583886445878150 223716160084974438 224554108205472558 242286460508904190) (.w4 226665093223094554 228072420863187642 229479752798509714 230887080438864482))) (.seq (.seq (.w4 231449991775590970 232575852991289878 231872105421543914 230183204056406446) (.w4 227086889078823286 224412795193071910 222442401634523358 211957916473506)) (.seq (.w4 250872469683249266 217060288813793950 218079406345879966 220471973713877070) (.seq (.w4 219909058122029166 217234964236933210 24952393359891722 49611770679460578) (.w4 250583448408631846 240035094499072979 241723871347022438 243271945065667134)))))) (.seq (.seq (.seq (.seq (.w4 244960756272798234 246368079618054306 247066467070450874 281159535246908282) (.w4 57218707516359453 180645145741043190 223293114397953254 178254996222968622)) (.seq (.w4 229759574272583418 233843040179135914 212310487973698430 237218412009692750) (.w4 252279165823425894 272828544198315786 114633723210045982 244398850019103018))) (.seq (.seq (.w4 179511940110556618 127305212484857174 175720780881661514 129975445321884402) (.w4 184022338587398490 261428201995309574 252139192991290474 9642680820603267)) (.seq (.w4 173037289945628886 154464412276166294 229757619896259622 137994381138792246) (.w4 342346223366640034 327293943510543702 134769298695462314 272686582511767014)))) (.seq (.seq (.seq (.w4 135468755583181702 154604621466504738 218642442302064694 143354289815360386) (.w4 264521738064039534 272543753431094382 261573925940829446 214420128567597062)) (.seq (.w4 212731209985759166 212027514007525270 176139716472019978 120264669020003326) (.w4 388377170275274858 137012366717559926 74243227868277134 292390213337159662))) (.seq (.seq (.w4 154604621480136458 184441248356829238 183746094880329326 162348387423166018) (.w4 140812277831671134 74533632082121846 178247853692486722 267195119181700798)) (.seq (.w4 272966837869679110 252136826222353418 309414449954205639 426928328420163990) (.seq (.w4 133916352455049718 265088824078837546 352798683414069570 154182632322436469) (.w4 101405571703056170 352802827956848718 0 0))))))))
def a12 : List (Nat × Nat) := [(3105,348489191548140061987098020212278497009809),(1484,7121172864868404502544),(1780,1918034247200073763807234704048818781937688587),(1045,2274930570706882476216500587824749815496515649),(3057,23386680305873060807032722013202056710670044872763),(2506,93257170629383025362427263767876989155547823091898581626097977517720712713939554570814384572713187991227681796982323292338905099)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 145315900199080941 268464960582659414 41319585096736878 183318865859253310) (.w4 135467540115036050 143354289815360386 121529860127792390 154604741725589026)) (.seq (.w4 184441248356829238 183746094880329326 162348387423166018 35537565643939166) (.w4 98029100532433710 81137427748433894 145315908627663102 327297491336758510))) (.seq (.seq (.w4 292100659478863318 38504835282579434 272966837794047126 175714888281693194) (.w4 261424259445760754 128708317987544330 129975840363317302 162346308741436518)) (.seq (.w4 92821705921207646 435939981642240822 44404027670371326 28651784846770178) (.w4 98029100617770438 124905794774961174 158824727438231614 342348375113929710)))) (.seq (.seq (.seq (.w4 268605698071014742 183323749372075466 176140674249725842 431158901434552074) (.w4 95216893312569322 328553923690696226 272543753400947034 159956228058059886)) (.seq (.w4 93243866784142182 127339937429394538 364571882628709 178245775073411742) (.w4 370077083591445854 182329301114760170 73962268293017542 183318904612004986))) (.seq (.seq (.w4 176140674249725842 143354289815360386 264521738064039534 272543753431094382) (.w4 261573925940829446 70862172875234302 20912597369160330 72277713427534023)) (.seq (.w4 184299862193933542 109996700488241650 261427867216186714 183737165598235918) (.seq (.w4 183879157236440642 110029226124718182 107878684394595381 71067076989966) (.w4 109991911315548750 81568797108147238 359382091056752130 128709151245537106)))))) (.seq (.seq (.seq (.seq (.w4 114775310935985230 73959832998710294 145175162451332574 268750485544046642) (.w4 456064828611829202 179511385843117646 105908157756543910 175720780962794426)) (.seq (.w4 143345901852631794 212025980704986222 261709337742089474 272966837794053470) (.w4 184440612559723530 183746094880329326 326129561888693246 180639858500242522))) (.seq (.seq (.w4 261709333438337542 111296370407185758 184307447059387237 430727781111234562) (.w4 137011340122206146 108864478198173490 106471167742642254 212308095544921034)) (.seq (.w4 435939981790617166 161079065736844174 60878151821660626 160941643963509834) (.w4 173040751456324571 44263286576711706 283943214008079450 95599335361545314)))) (.seq (.seq (.seq (.w4 72977668546038898 44263286683009534 261427858259512410 252144514221020250) (.w4 107880217614779367 108861519005426630 252421062934202866 176140953411722870)) (.seq (.w4 268746431109078014 35690063857222631 261427592136298994 160518800175471886) (.w4 174693777999465110 39618807881993950 110409231900156870 74243227860406070))) (.seq (.seq (.w4 106472817013621734 135468205815832186 183746094880329326 22870471220338242) (.w4 417078804473775342 176137882437485730 252561753140435966 39768172813455826)) (.seq (.w4 8937502714167494 93243918398456818 274516178504845902 183318951876959238) (.seq (.w4 252136585946141802 322219150710903250 184296830113883514 165160203701261426) (.w4 212310874457841274 435939981790617166 363353909206389646 160794962108949445))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136870447998897834 89724355846278210 125330553823234110 35125090901892798) (.w4 162345591368782886 264524482637667962 435939981676449546 160938328267494502)) (.seq (.w4 44403375527493906 41741393532354562 252136585690158170 106651539374282642) (.w4 173042362003032733 132087014068520986 261427858268030182 252144514221020250))) (.seq (.seq (.w4 137716303216020627 133914552828627430 261284088528573286 435939981676453130) (.w4 106229936775173222 173039587471067805 161638064117716082 160371010177404050)) (.seq (.w4 211963098497802 155727776822525962 334754323214572694 106614048448385994) (.w4 274376098251611142 129975204645641474 272543753685898346 72295078367710)))) (.seq (.seq (.seq (.w4 183311852429052890 212310195781964258 395510781397245518 304489939139760426) (.w4 181484661382918122 176978463539539862 23579093595655082 22871197019210410)) (.seq (.w4 106749387073978954 183315532866465358 176140674249725842 183877495110307594) (.w4 272545840805130342 298542651835225198 63121418568532670 57069053675766410))) (.seq (.seq (.w4 379647232889659614 271553712012729302 272968684694347386 251467717653765742) (.w4 109709616080686157 184159485415067930 430177359678081050 261709337519785730)) (.seq (.w4 435939981681562510 272543753414054458 179516204869948326 108828947113776250) (.seq (.w4 161640375056402494 261714487442609166 180604752642380710 106198527840816410) (.w4 25686526819374198 23011285868412938 251439229042887746 272966837866929410)))))) (.seq (.seq (.seq (.seq (.w4 183879157217041418 338690304252260454 268605689485918814 257484232542461398) (.w4 178247711936546386 183740494325814158 184268230915857406 106229313807256522)) (.seq (.w4 43422847710867373 298859426328019954 63261936961793986 26106810532954766) (.w4 23862647466176102 431579705236986858 56938650118328878 181484674168717918))) (.seq (.seq (.w4 212310827213200386 164175655553277518 135465272216982438 183881845911524474) (.w4 86589391706730598 89582085038475550 138419406527991262 173042074306416458)) (.seq (.w4 17944568851271474 261280497939975850 129976664934522122 252136817874375786) (.seq (.w4 174694632745147970 146018694209154046 421443921872486466 332497880770220590) (.w4 23297674459159702 72974601820908110 294915408996270094 138416674901132538))))) (.seq (.seq (.seq (.w4 252415925937963986 183318561022877258 176140674249725842 272543753451671306) (.w4 161079671498413162 104362248633652170 34453194808169454 184296829812671717)) (.seq (.w4 156012258497860722 184442072716612182 184019641582163050 176980563606180322) (.w4 252134463993482134 35678170961839059 155735031140652150 41588578650362194))) (.seq (.seq (.w4 184442072716607954 184019641582163050 176980563606180322 252134463993482134) (.w4 21365914002424787 10074436365123841 338547711173656578 274235322110117022)) (.seq (.w4 252561753140436598 176982672302216078 332505176760622078 44543417212143186) (.seq (.w4 165165774170031342 39758411360436830 92819219148903222 178249429955449282) (.w4 106614125756746646 106650310930144842 0 0))))))))
def a13 : List (Nat × Nat) := [(1073,28912189685173932294260260931042091022),(1307,4138086977086946042752175562424393),(758,85405211203672175186814306482202460171),(938,29232541875851886755030853491228751331936661012511),(249,29233333654403772577894218106117774897414339428393),(754,5192846565572911133538392564277293),(151,2141045782574594375059879023706179093227913248),(757,92569876756439028242951095624653963568212782691389454203104575492)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183881236109265877 184021960622551142 72560475751813602 155730117814946711) (.w4 311390920820593782 212308095631823322 129976445882932814 272543753353761338)) (.seq (.w4 385000703228447290 311424571959349766 164452462064502585 494597696718662) (.w4 350379195315717898 363460183710303222 105062916781450674 164035021198922698))) (.seq (.seq (.w4 267199036249550166 137580187147767382 74804524196891598 90989571576891454) (.w4 79308386037476038 271557899470967682 274235360763256390 261568329624657526)) (.seq (.w4 135465207864302854 435939981676450938 184022583463580774 106650207831403198) (.w4 182330443535821041 309697827734619550 251291172939174218 56939646321237142)))) (.seq (.seq (.seq (.w4 54676516725661686 494507548280238 252420972908060202 265087046063038022) (.w4 176140674249725842 292113840636367326 184439255255158310 91270544093810286)) (.seq (.w4 272543753443549938 252144514221022470 11059430444866826 54712130288558218) (.w4 27233969013981781 160941648277472002 378100047869290811 71869882500618))) (.seq (.seq (.w4 371343523372663174 334886775561985198 28219616673602710 160512774064505446) (.w4 163336947150564434 165157669813949554 174730597979725354 292105499729145846)) (.seq (.w4 129139799152205270 137580187147775974 74241307983810018 385271651154069558) (.seq (.w4 271558346122142450 272827942911021574 261567092732141166 272966837870206214) (.w4 184440612559723530 183746094880329326 160938328267496446 60869789823501126)))))) (.seq (.seq (.seq (.seq (.w4 28219616854213298 431893078939606022 101968964026831113 182334699844735126) (.w4 1341848717963330 27944588383813678 258187919607541738 163902100501765294)) (.seq (.w4 285206442321580630 274376098250432518 272966837877150822 160941012534235706) (.w4 252566151028081478 131378718271250347 72972776534250610 1338339767947862))) (.seq (.seq (.w4 333900187430104930 274235373646971382 252561753140434010 252136585946141802) (.w4 20904916880298430 17949310778411102 1344816552149438 137714151365869658)) (.seq (.w4 271566150072994122 129979400782945862 162352442106909802 160938757764224102) (.w4 183311852189451078 431473662632598526 1342338579637521 27386607855143062)))) (.seq (.seq (.seq (.w4 384995729682800166 29489415271551494 417083241345647778 111959967702162442) (.w4 181484309232423846 211601070919065902 377250335855281354 428903120426439694)) (.seq (.w4 13445371535098978 17672744836465014 261286846095364538 272966837867060490) (.w4 417076820226282042 22870260623678474 90005843715851467 77338804201140126))) (.seq (.seq (.w4 26534580725289830 431435673491931818 211159945773666 257480980903428106) (.w4 272827324466267842 162352441944644874 183881845911523082 9640619050086502)) (.seq (.w4 72295093044462 37788537469471706 431852998096923130 183311478417337934) (.seq (.w4 272966837858145166 49621503085583370 41741393835130894 252561753140441078) (.w4 178247282603791482 184021960629224262 432035280908921534 160659494466553033))))))) (.seq (.seq (.seq (.seq (.seq (.w4 252561753140429098 27378335619908339 211963098497778 182327162121682954) (.w4 256073718033489046 35114486794103290 17100758080106550 22871196975957762)) (.seq (.w4 492682149954122 417078804875902978 173042104209310882 92819219071964006) (.w4 160934218132296130 212308095633005574 183879157326093902 184021960622551142))) (.seq (.seq (.w4 106615023459314366 113794486617157623 103373950899129894 400190043990199150) (.w4 144052806066967030 13166598366473327 331086116267695214 14145378301313526)) (.seq (.w4 292073279921390054 128712883767942570 74241282229341734 128747689941993798) (.w4 251146449787495697 174726131049759814 14145378300397718 255519099078541798)))) (.seq (.seq (.seq (.w4 38499354783318390 159950988209495142 14144639651488234 43952924745469550) (.w4 103056377730368374 345312727147548806 35255825480487846 434251058721919474)) (.seq (.w4 378935689553183982 93243918398456902 261709333352483406 183881236109268882) (.w4 144047244004765798 183311839409542246 8385375367830526 44269737955361222))) (.seq (.seq (.w4 17240593591763318 633535606228206 331096505590677506 77340582069601350) (.w4 268751486420586910 24420022658342354 494331648217646 272686586947247054)) (.seq (.w4 272966837866667594 144048747243314186 183877662563305682 162349010193166438) (.seq (.w4 252136804621947326 17663729474378703 305475561122894694 268747410616560210) (.w4 431572656958414290 49474224374087690 252279591123364390 252561753140436550)))))) (.seq (.seq (.seq (.seq (.w4 79450708195480462 435939981681561198 41311407330890854 212302847163700314) (.w4 292073116912655950 74248360337546666 284371852779653174 250447722880770802)) (.seq (.w4 79450708448318526 271558423760016366 261427867051956106 183877495110307594) (.w4 272545840805130342 208929756066813038 292113118021389270 127441736628247978))) (.seq (.seq (.w4 78323657245663734 73959815795640646 314771150264404514 271558346122136122) (.w4 261427867051956106 183736925105105598 30060757596315202 276873803177333850)) (.seq (.w4 74242845623264946 164737316908896074 37655084271997798 57362112179404814) (.w4 158691205708187226 129979143141263666 162352442106909802 161782650118411366)))) (.seq (.seq (.seq (.w4 334749740336611650 41318017031800578 212303224921723790 264558988405055054) (.w4 404841072582535761 174730872457601626 252276829193701978 435939981809491526)) (.seq (.w4 13722251010183642 72295348765398 252136585578621458 272966837645411394) (.w4 309416699438537738 132087117255738578 138004023302229814 83953839621214774))) (.seq (.seq (.w4 435939981676453214 11330285041947750 334749740354175366 41318017031800578) (.w4 212303224921723790 384992680293506638 173079620909601286 15692777591089617)) (.seq (.w4 36803688814555498 8093558805169162 390627367913455622 179522364052156402) (.seq (.w4 155731311675377874 72295348769910 38351311360174610 272686586862961314) (.w4 212310874478026314 384992774782787150 272543753406059014 272714985442055274))))))))
def a14 : List (Nat × Nat) := [(741,2535583484940263791203936513572875),(757,505133036973360277803825176592),(388,10709394548865026396549980530769931),(2638,411109950600584574816320820702449336860686),(3068,87399053197349548996170017072622977035),(1817,10709337595462453396760830861852683),(914,8133835577626077447517568593191054),(314,792339657751241806858850598944),(1266,505128502948039818541137231888),(1857,347121913467873528993480568700701323280400),(1937,1563298120146204902304702990377545028893713922007555629072)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159815112715342937 89584082243329607 116745833335164726 261284028378452838) (.w4 252144514221022474 44274964943899895 21463319550692598 63130970836631558)) (.seq (.w4 8092927460707274 106749400094932994 104358121475478646 79451790764343966) (.w4 274376098251608482 176140674249725842 435939981676449546 183311495812158566))) (.seq (.seq (.w4 426787267757054974 394981111856431898 8092927460704262 431863190008571414) (.w4 274094584533298766 252561753140436598 252136804611462030 402447762536965411)) (.seq (.w4 74805864249888342 400613987359459390 129975204536323422 106751547492314235) (.seq (.w4 383304143758632226 272966837645284238 252561117454741070 252136804750656674) (.w4 82826844590747215 223967659884610 184297555936741126 272824017448930890))))) (.seq (.seq (.seq (.w4 176140674249725842 106187352089366126 183881845911523082 162352441935736934) (.w4 104360410462465147 106198660755697230 252561753140434010 183877495064695694)) (.seq (.w4 23722584163168358 384995094083867710 92821704797426182 421443251457820978) (.seq (.w4 63265896914947658 59471804447003630 165160195137938810 272684447840668618) (.w4 178248936030149894 135463799115680726 184442090028477118 252559017219659666)))) (.seq (.seq (.w4 272827315761913410 183352139239857742 303219569364370661 23857055392794534) (.w4 378099120418920234 69737163148952142 70375232833330 433121546765271054)) (.seq (.w4 272545776613138622 272827324435602430 164180045030170222 289573358067745622) (.seq (.w4 433131202027133942 274376098232337238 146978341285861258 150248300595982434) (.w4 160942026355321106 120439780138753746 11330650012330593 163754327806257426)))))) (.seq (.seq (.seq (.seq (.w4 79459697554305122 357685235226186210 384283714160504862 129975831601556038) (.w4 386401081620109046 272968053352902678 128989054439207014 147565526500184374)) (.seq (.w4 271561417019689046 165160452899542922 72294296424926 195414919911518238) (.w4 357689079396243234 435942064868364766 357724551324181382 252137375959166997))) (.seq (.seq (.w4 304456538337783910 163189999322865066 162349693278815454 73819069945688166) (.w4 252559893474778798 289573358067745622 274093953240210422 129984287453978230)) (.seq (.w4 289579109796484906 252139527827951946 289603483792514638 209067838940059173) (.seq (.w4 307586529061052502 209211157687243250 104358185538884126 195425730264246926) (.w4 202029938261563170 272968053352891222 73960206866002022 212029313604061234))))) (.seq (.seq (.seq (.w4 202074764719365130 155737758587754229 202040456547866210 272968053334288310) (.w4 199189647281827942 79451227794378078 63126916259065886 206813741600015446)) (.seq (.w4 155729997622094506 386401081620107602 435942700504522306 155026279856939910) (.seq (.w4 75087953380051014 212029313604061266 386434998948666378 380778501097195265) (.w4 252139527787058622 63091887541396358 195425623019028482 272544453504603938)))) (.seq (.seq (.w4 164180045180640254 163898800844935766 163187044327300982 380776972229345282) (.w4 272544505081173818 435942743474641918 74382036923655046 252559893474778798)) (.seq (.w4 263118120251658838 92820340124623310 189650133030220286 206677913138958666) (.seq (.w4 386395691292099694 162349010355163642 73967315144875006 212029313604061234) (.w4 205382096768539658 272551909759193238 271561417184711174 85045187755448202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52575322957648302 377079843992838266 273813131061828634 255235219824477655) (.w4 17804985805541966 376940051396101622 161778848852672854 97040755316916567)) (.seq (.w4 94791597223381866 104254475328334299 161778848967098709 405078048481935706) (.w4 431013086434791970 74241282229342334 303047724630610218 13870474530464274))) (.seq (.seq (.w4 6262820379503154 154886305985298606 72551512199238214 377075634922390642) (.w4 212607336522954 148444220946448386 102812573179256549 151374620588612822)) (.seq (.w4 398641210077810946 263116798579384586 120936751991430490 102530385144515214) (.seq (.w4 265504417959186690 284750837537774974 152361484621385890 164881902802380954) (.w4 11619648886640106 49330042650432030 254250014408114182 48767178548257802))))) (.seq (.seq (.seq (.w4 42443895463805102 272123645603683898 49611908124023851 51447311203509282) (.w4 51476224827005966 43991303496608361 164456240493597186 155167666126005290)) (.seq (.w4 74522783125934174 102952618891610174 95880565616483546 268187720268582366) (.seq (.w4 259734151026117258 290661214993718494 74529191068633550 102108189666379838) (.w4 259879698701813906 290736491864071390 377108168124474297 321832952634878602)))) (.seq (.seq (.w4 273813135312357181 136026847953461223 67635870717414926 49337867964983714) (.w4 10626789609145942 24138534431294638 362056724783665654 74523057885219130)) (.seq (.w4 327113607619217474 352058793895075210 136030850665220666 268177575555665691) (.seq (.w4 85221409046989186 88323238702025230 280990837506118078 120827289218779270) (.w4 147568275346728467 149958085544322062 264665280303532114 158551244400071250)))))) (.seq (.seq (.seq (.seq (.w4 126322343552422482 79877099801484594 120827289278287442 45249053629321214) (.w4 25016851301860074 42442259406596873 276340757895884415 124906803760533178)) (.seq (.w4 150387504758853530 418738711881912862 49469237910112230 53700558388668894) (.seq (.w4 3870626952290687 16679550945930878 18375448544870402 332177816337843702) (.w4 275775617740636482 124906815856418454 368107351398878706 267195101903393294)))) (.seq (.seq (.w4 69456116357632558 256504735019641470 16924030154381198 273814690298136426) (.w4 255094478028973067 349382981653310078 53701258510670970 398323572463571498)) (.seq (.w4 10635817594225458 407788970857671930 52848531110437534 45811553904691122) (.seq (.w4 44543417212142042 253364277399192814 254672252935940622 380063702587868430) (.w4 44543417212142966 256363210595599598 164875550612333110 159668791557816710))))) (.seq (.seq (.seq (.w4 323665890306202743 65803986396585945 57491283367369754 57950398144644718) (.w4 273250168087054141 33883583326488395 52954622125482845 377116899789440874)) (.seq (.w4 89552141773774026 331238669057593598 410891195495942334 77513536335974026) (.seq (.w4 159679988577012193 38493934606921835 105353796804248390 422893872558287587) (.w4 132508281955624449 343337317086701447 162627006317136014 49057534212279822)))) (.seq (.seq (.w4 29625414252987226 74806022376490354 342665580106813106 140534566335483785) (.w4 42160675786035054 61722556276605702 387379947461608122 61756929129651774)) (.seq (.w4 130537243954720397 90145077064471002 419331270083284446 128603752774831662) (.seq (.w4 128566188917335625 261005633119657190 207490208447140314 207948300105361858) (.w4 350328234 0 0 0))))))))
def a15 : List (Nat × Nat) := [(829,348491185065617661280106277917996878143519),(1302,61661194207524391911759888),(1468,2865992879924044435307795979745558203294154798),(2541,192333526604554910207237201467903844247762983381737503),(1061,42540468506025561140788132792012185658),(1131,122713866717087114120544390),(2078,14020088513049668624444),(373,1522293097760612442),(1813,14020088513050138288188),(2298,871548477969045276132095811613),(85,427441511263343291929506060565998041530378),(2678,42373970153589658114789530718195449998),(740,1064705511587946943454022803598),(86,10425460620849589047053832748761098),(2878,12839366271999406604316),(1100,10364945208030826743322408104951928),(2153,13710735062335460603972632249166950753576160105495288835473437),(1094,2854842514803390550243871488795763352987435134),(1098,792319408243763261819368767517),(1054,794791962780291469450955431941),(3096,1332088167403377932964992262283),(1877,2854839790384216280864297623421310437848006802),(864,410085487555616300739569124792064540770557149131685950),(2598,743261100525985275705365506118642642149515),(1802,215079559700925837752324789514855558291463),(365,34457964946244329822887943),(2523,1961803838395396102937495694461201054033660561752959549444),(733,4806157718511583309638513994260418671190392971),(725,4794989650564542966869402290975021848440430638),(2065,2698714156719591374692804428866598528974151726),(2286,699656770164794263142556665312162038956061),(2041,13798705064518621773831),(2071,42041906558424532461431689390138155086),(480,156561022406971749672075341),(674,94905289007684416478371869),(1047,283148827878259860713922718170772287848582),(966,43850312724702221070626098568064759276672625402001),(1023,6110751312625239330779564747773987616327983250),(177,2170193290899863866668306776764131150968879524757956214796),(2211,321265604948981783237475065962634207838354),(2143,17677691721094838750250548269289111172786319661943213248479263),(502,8136092495504829334800474212954850926477421166463574773850129),(2706,5731512043256858295739027203193725404880044063),(892,581898014532179923046700564557),(80,12698222894887311106720422679242187114626203009030),(2306,215077399543141221878508394618482510258183),(301,2157871962869054384444727214223505157488254184993826537503),(204,85574372999633195586025452807362355731576904412359389830151643153),(375,132058721646887798314473472471092939340156772312748494628761894943),(2691,3579458822630356572043647139821582170515046429),(1821,10466040305916608508798890812899357),(2299,82209870535548805429952520),(411,878969165958921530184579883013),(466,926053502714209302949516664886),(240,7748509380825207325294937426870327),(498,7139962816313078616227404832825369),(1842,37481091152027296295649308),(550,49876564747614233008253583346043859149861894103070),(3098,4594282943112869350022824758708724854181478540),(2336,6490650876936262513245202986303517),(2744,1059753145750410500677114667148),(3004,76774168945789253959876672),(2529,745937998866312985639803492051871419449434),(547,6133331088201590912035428086076566858760339595),(623,673482907829456808773895323665),(2919,5517171973080301828983172949458952),(2434,22838661801533472553672804637318844616290818162764),(987,91389495911848797988033001757252862114),(438,1066711191250734288634948665687018165120129340436589395975),(2134,4888605470062239726119616148283532),(913,176616263809037527082393337586229464163409978608156748),(1854,39216688513380063621963971322597957708),(2672,42207147255369041910963645850057687112)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 8913125683308993 1196571732026542 211121265246602 55100438288074302) (.w4 6967079100417150 13874361706906751 70375544522102 159668035642790010)) (.seq (.w4 316554099806772818 44965930325313094 330390733989057066 49187788696529374) (.w4 13862644750942214 52425107414647186 203160918851528970 116041617557619574))) (.seq (.seq (.w4 395267577717133818 283801537006217490 194997393082881814 252701880695461118) (.w4 377080999333923558 13863671525219994 70375218283894 34030999465034994)) (.seq (.w4 44266980516894481 207948299878204642 162205725876884906 350234706985588394) (.w4 40051878046670250 34551283203641850 120124340513740458 102536501039931314)))) (.seq (.seq (.seq (.w4 207944589302500190 80999267273085350 160935695374813474 153195902331458010) (.w4 431010828047813226 276340311164915170 277892125900736650 159388201452767390)) (.seq (.w4 55098750366288491 402861462148415898 64109965556388278 381611797830767178) (.w4 207662980999087462 277753905285898114 59326621679161886 134234721231247134))) (.seq (.seq (.w4 12878839606346121 93801748622542038 52428809750516926 116607209081604110) (.w4 263116922986237154 303933895792989970 279865027681128430 82265904668284694)) (.seq (.w4 160797530468324606 132509175170403046 148550688918671098 431010845228208226) (.seq (.w4 276340311164915170 277892125900736650 272268161595050142 52433959361118506) (.w4 207805256111294478 298298048037587646 303934668768878038 162205725799683862)))))) (.seq (.seq (.seq (.seq (.w4 74524939168453082 73819069738321986 277892125900742318 72697249136349650) (.w4 186829335853605282 33996412059069098 162204798054110630 195138130461138606)) (.seq (.w4 40046045522763482 207379066532070866 86488887121381534 208222151406846934) (.w4 276911683727854978 345026154191982066 120124340616637758 102536501039931314))) (.seq (.seq (.w4 85502025198275422 103092866774010530 73959841564919886 74944973919029318) (.w4 276344387089270834 283799492540435174 277610298747459350 158686399609642714)) (.seq (.w4 81982101742881022 162204892544305442 70585991339787 273675572003930478) (.w4 52432426261749302 43981459459705695 325597534436656782 378232328531935234)))) (.seq (.seq (.seq (.w4 273676169003862878 164881679373114934 377074041387287666 56788064327239150) (.w4 70392382031222 10485344474694042 252701880641071786 72695789719716978)) (.seq (.w4 15560286460480351 429039966317521462 14425594704625886 10485344744046982) (.w4 102394831649581738 186831861400930322 158686399532572546 40047527286477314))) (.seq (.seq (.w4 102424084591085010 389775736090597065 64393484831237718 161638081298503310) (.w4 162208616413209766 64952487857691662 212465603117078 52425936342811018)) (.seq (.w4 306040008934135038 265784711860389902 163197575493919270 431009067087636958) (.seq (.w4 13725223093338114 10487195605076022 384289942061654706 272265087218816910) (.w4 183598008725348226 252699123324491174 52425936566163338 73794087045502206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212174255865399350 16255667637260838 13159373920600538 159815138428654094) (.w4 54547852405277135 49469237910110558 273390875704371678 10485271457376898)) (.seq (.w4 72556512664945102 195141188560029714 252701880727311458 16296134614516850) (.w4 69182549676984217 397090825583396654 325604483973580430 252694480327092866))) (.seq (.seq (.w4 164881688009448466 377080990644372594 327011961955097710 49189888986907078) (.w4 35817692934635994 302937862457590762 408209581350781302 183598008795990878)) (.seq (.w4 82406642156639654 252842609595189538 77903970142061682 53841019755532734) (.w4 273109435190290910 49196284325996666 212173491103933106 283797547217912198)))) (.seq (.seq (.seq (.w4 159954106364007850 252842609595584926 52425936566163338 41734822205527294) (.w4 384183035811796682 68756372893803961 20618821645049610 369648814904121098)) (.seq (.w4 382888679029022298 10485408896450990 183598008795998886 252839740554941862) (.w4 40044847226886026 201749566997857746 159808678791546018 50181631243233547))) (.seq (.seq (.w4 271983547810644242 14989004575419414 212028737830846770 279584556532997142) (.w4 272124268316661514 195141188776045022 189085697017320546 212028737972537510)) (.seq (.w4 367653623325989910 279581353889440838 195138873676210866 212025989114565730) (.seq (.w4 9051921869249558 312518955426586170 397098595289866166 774062675394838) (.w4 13722345361702914 93244287618449782 72693118241281806 183598008795992662)))))) (.seq (.seq (.seq (.seq (.w4 252980478043297190 189082415517998094 205266900411943078 288126136370529430) (.w4 55532451879782174 7108774369888174 59039378705940846 404421291126106606)) (.seq (.w4 15270346225560194 43007026150048042 41729926058153674 194997745352774078) (.w4 252701880693494210 189082415517995598 380484200423196838 158686399399793086))) (.seq (.seq (.w4 14011001583375614 377107609729433950 77941096054857314 288309895349478901) (.w4 352700589745062 272124276948797018 249782213571189690 36386797614475777)) (.seq (.w4 283802048065242118 326969227932407206 69182489306793990 52432426179692334) (.seq (.w4 207662126556807867 409375179486726162 395015484498193369 43563151094514537) (.w4 82965013842298082 377250808285041074 403565153892244530 56506327101939966))))) (.seq (.seq (.seq (.w4 492600536793986 328131582321821618 73970042394847722 268179632844509754) (.w4 195138873683156430 252984111590217126 11194959007390734 206538034467901994)) (.seq (.w4 296995634716412722 105629642039822018 161077115745807494 403569096811020366) (.w4 79587635954124818 163478646728499190 377107510955287262 37367304296662538))) (.seq (.seq (.w4 24558693881021326 212170072563326562 52427272198359146 74246745546491534) (.w4 297598157431441478 162771377364607134 183598008725348226 163755994214372774)) (.seq (.w4 94087935384820862 117732679406655214 200202618577160058 170654042441288979) (.seq (.w4 63549317814493962 346999098835275966 128990024944779278 276065003823107642) (.w4 301961010856788370 127018012242284170 293798893839913518 273653038))))))))
def a16 : List (Nat × Nat) := [(2672,5152239655196416248896378998079560),(287,11249522700782029074108805274222273063025230103948034299789318),(70,53337585765750323669125067141091139604),(63,436943829086852425106282497049573036630036),(1986,2832476427247692814572869311851870189307625537),(2345,8136080235540502385388857328547419416284797022052841236406284),(553,190083635497483274677758977219346069710760876211388423),(1774,20937653390780755050311774953892233223),(199,234990649281695450887066720682598048686587929711509530),(174,702363576986987382518066995371367215824925),(2806,708129207931976209060656758798),(836,320290826567700383641491340688574474743733222959022124),(2087,9545633115215186743538658065298822097410554167941894276189995200721533657508313629490748377633559401775512133638)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195138873683157149 163475000275571810 256077630399123998 207525898452669754) (.w4 293826909817996778 200209464823718505 163890615574140690 70029929545668198)) (.seq (.w4 70392506942502 13722345479540942 2465176314775622 212173448411556114) (.w4 72699878672899094 195138873683153486 275498626536641634 206533438852895222))) (.seq (.seq (.w4 189081157293773342 189117625815867098 277753531569348037 130682783329099474) (.w4 77628511565614946 48343458540727579 11197281756353266 335562010048923066)) (.seq (.w4 5418820655579438 49611474326716426 250309257576649122 56938134722223027) (.seq (.w4 323771571988791298 253264723482585566 273390910063582234 5454838646217651) (.w4 49611685092338141 344325622281114154 132656496897599035 259741512402144910))))) (.seq (.seq (.seq (.w4 126601391885586842 343049747458467359 272405713052836298 282073827260309094) (.w4 282148489958461810 337885835295268773 149010319208164537 55381904631209981)) (.seq (.w4 260722696546390570 214560827399935922 216531212367370190 218923818392033314) (.w4 216390517831309386 213716415355492338 75378653002045354 404376409963301070))) (.seq (.seq (.w4 341192793929221614 78323141804626334 89481960922488194 6132013148733609) (.w4 41599422216241182 382876687510077898 257487006739144294 16685108514466314)) (.seq (.w4 1020586288021726 5956414196884814 1090752048079610 22307568380748741) (.seq (.w4 276205741188776178 252844834612223659 379219281984138423 252696031040963906) (.w4 252983978490270226 71800099144990 258894497890370866 258923200955093518)))))) (.seq (.seq (.seq (.seq (.w4 47641068125226305 379217164521112886 252699123417820034 252983978490270226) (.w4 373307615230395678 377113957931621542 50737602219672890 56083891257279862)) (.seq (.w4 252842609595582006 46096494820531794 329406517778491935 341502451198239891) (.w4 160797491836692502 104079678435171754 6132129109150607 10920011565072458))) (.seq (.seq (.w4 55076400631977870 311140395329718274 318567038237091381 55944536816034598) (.w4 303609081159288578 237918401627882530 236094363219729014 234831750207051482)) (.seq (.w4 233133283913831746 278591969392657730 235251046428121686 163758030031625962) (.seq (.w4 373733380606470522 257767846162539446 274658930496805367 231731363638352858) (.w4 230605674219379114 229198337952389790 227650277118778058 226383691261745910))))) (.seq (.seq (.seq (.w4 224976359326685990 223991239856692050 223006111797025650 245805481830587282) (.w4 257768572067191690 257485993272482978 247635240976592650 249042581525961622)) (.seq (.w4 243695467502051138 157427213978509002 73819069783937614 141099582266479158) (.w4 57351984890714690 316600488466382862 124907740336427606 273106089105098842))) (.seq (.seq (.w4 219064603126601862 215968288186112058 363742573647042534 74382036916446858) (.w4 213294189953359534 270715042302728098 283808546411717694 162772721778758174)) (.seq (.w4 376410755838711706 186557400087701963 342486204952412238 55108375362212350) (.seq (.w4 198659827503923962 256783229235828074 273394058376846326 124346568460403978) (.w4 335875021890987658 74524939280781226 49609979703920706 368385416209050078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 276340354162035638 283802138220109518 162772721778758174 192892411526356562) (.w4 347140501922185338 373592660337696346 321666935073742722 74382036916441618)) (.seq (.w4 209604792755363502 163759554775691018 321666935269691934 375393554043834898) (.w4 175575387750468138 289426981968347470 423691834604982870 494382995676682))) (.seq (.seq (.w4 384296161232618782 252983351275883446 265084688045118362 273253320775507214) (.w4 46940919795752538 277331237624940086 163190115337012535 183457632168651130)) (.seq (.w4 202427180855137694 305060177921639242 187076894608528658 156858332516394682) (.seq (.w4 52006575986911150 101550114649342126 73960206641205506 141375370565060658) (.w4 145458600496666438 277472391530088518 326452331652132618 163193778897490478))))) (.seq (.seq (.seq (.w4 273387538559478142 133500153114296435 19070520406906054 87054153348743282) (.w4 277472391529564214 209914278315887882 163190115206770442 373592630268471678)) (.seq (.w4 112810986264887411 324471011734128330 90289337411638906 424123466010533722) (.w4 147428229389554082 321660410883932666 124350068814451218 73819069728754018))) (.seq (.seq (.w4 373598729217578822 105346960237596710 74523058013541650 191517005064898626) (.w4 10912195812206169 90284965134929334 63123205404829934 373592660337693186)) (.seq (.w4 321666935073742722 80435269452501522 277472391530088518 355822311377540370) (.seq (.w4 79167841850821950 147430814929324550 278877043421818646 373595679655009990) (.w4 84515260612414278 73819069735438762 105344271403387262 74382036859035890)))))) (.seq (.seq (.seq (.seq (.w4 329788831079800494 98730829258362158 6975866590926554 146020128726259350) (.w4 209774013509865706 189790346524429158 424253281213423858 362614702281922374)) (.seq (.w4 217512202276106 273394247393421994 278598321690575238 163758030029135602) (.w4 373733380606470522 83817491671360438 74524939075521730 73819069786032194))) (.seq (.seq (.w4 74945004051696614 393406427834031790 192880871722254550 321666780413629746) (.w4 382634992374714898 194289204344718353 193691071316433914 162060319610841722)) (.seq (.w4 198796016738405679 165166315478910986 190918531229491130 115618859743513770) (.seq (.w4 114923560383490286 74382036916441346 353559818739374 283804857233507710) (.w4 162772721778758174 195978415225511490 349949826175835426 165157665327221486))))) (.seq (.seq (.seq (.w4 53551900928054634 32828306726392282 146021043312723022 72836304005960254) (.w4 198799392675140182 6966774139752687 146020300456927566 156864225448366654)) (.seq (.w4 275213685733791246 152499060925734538 36105202378937650 117456500155027378) (.w4 162772721615840434 277331237618785858 251573257889193710 49609979683740666))) (.seq (.seq (.w4 353920389940270 49187754358539646 163193778784905694 52144702024392274) (.w4 194288676297053634 55100253876954039 52148232402568854 118721886826758678)) (.seq (.w4 124344670020510898 74382036916441346 73819069786032758 276340345525702754) (.seq (.w4 16970268569966474 49469237957690414 262411028015819230 176566584579399554) (.w4 273110474399486406 148589554266346962 0 0))))))))
def a17 : List (Nat × Nat) := [(1343,30877054555513335709209322721072943611508486004742),(2087,1332099956090515311011988521106),(2886,129364397674610656820936849),(2244,370269422255685704873506885103623711490053),(2014,21269615559050441578289060551531405324),(1772,14250912238495305406878161570596921782150518398981),(38,85405211164061418586416073707280875534),(400,1307303371317883785880359534621),(2446,15895703742813761462454053960553851910310536167431),(2439,340322580571018458319185807050807511761035),(166,18943649036303379437269843513522274311),(2004,7849918987119637201414351483969670),(2400,4103835329461936246978643214589205129246408782),(1058,92386538632858992586788418139564212438),(67,58493009280388875993130877003993055304),(1514,47596937065290906320906),(563,37272819097251688352896872192218728893051416133656),(2313,2312457167423911006330355615768583),(635,1337039623631770429295221096476),(55,384635262359091091627347864364761412650499707657977870),(2387,10466079906396748995843533637271564),(7,715978027728349699360882067101637943590918),(1962,3300907767102973128359929354135583063778959364),(2861,10414381244329529590638154636987282793765577900046),(435,10414414702252476305062989345477226224942080688139),(1839,1271288132789582810980481137762167245993246731),(2784,1271288132789582810980481137721630451300401163),(2695,480514925867677704719743340272685624180747),(2340,5375064949635590888297716868661113262380957836),(739,1819973313266860193796460784360364068990266148654287841047389966254192),(2339,85736747369538452644726865055755411470),(2993,155181886984047726460043992483928519827460),(2210,871547571053319634076140044317),(729,702362912190405705202674301669712003801092),(333,1739021059816068466341168582370348058307145067584598680929014934405137),(2674,42207897714435454304088639992444346432),(2319,386140244183168161194157038092198217052102491479072802),(256,777503118323520657636616069149),(843,129186471315651132242490272062944934099661324784390170901913772057),(821,1557165893207726403631033915611308288538307315805620297760),(2479,33618552271903954630986139768943058654917730476057),(1055,345758956190028341592764393205157196963865)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 327395117104304253 197808749969088138 63544747711077514 353559606525966) (.w4 283804857233507710 160094281388724766 196548237158454794 262411027829038786)) (.seq (.w4 321691287792326054 157416562251732493 124907740336427606 249604406223767642) (.w4 353559604957738 283804857233507710 160094281388724766 196548237158454794))) (.seq (.seq (.w4 262411027829038786 42186635918644646 330526524851031253 52143812853048246) (.w4 68047724539354258 252705668752932874 163193778793944514 198515113014929790)) (.seq (.w4 277047744003645982 192002406311204262 62849469920652526 55100412702432906) (.w4 198656120968380966 152217113587425522 349665895776719446 158263980805525426)))) (.seq (.seq (.seq (.w4 73960520169883718 249604406223767602 47929131585966634 56226140574385934) (.w4 252705668752932874 163193778793944514 197814994709585490 198795776426315930)) (.seq (.w4 176568482984569214 55284026797527494 112244059096949765 53560353337573590) (.w4 194293928945583178 360086096284682826 29771865197188434 25126557288432474))) (.seq (.seq (.w4 124349257040200386 74382036887996750 373595280161185454 16960381323248354) (.w4 252705668752932874 176566584579399554 273110474399486406 192601071990937042)) (.seq (.w4 435940321102206402 158824942185523195 92678172557517634 83814016893915842) (.seq (.w4 74382036855884278 276340311164914018 278457631421175690 176566584685436198) (.w4 195986330780766662 190884962964282658 18090653663699350 360081779574113114)))))) (.seq (.seq (.seq (.seq (.w4 251857412963238602 276340328345307470 493373863171978 283804857233507714) (.w4 277047744003641886 373734144970658226 307306364024329114 262411027959842462)) (.seq (.w4 327400326899635622 25123559611113098 194711232133269534 55245341897728882) (.w4 47928800863262226 49609979736818402 377107609729435198 283805153417567246))) (.seq (.seq (.w4 160094281388724766 196548237158454794 188249694518058690 39908278893909494) (.w4 251573270542485026 49609979701828598 262411028015819230 176566584579399554)) (.seq (.w4 273110474399486406 435940321115837906 357126532071527778 28640991738664298) (.w4 72700905257764338 251857412936369262 276340328345312386 25977467824707466)))) (.seq (.seq (.seq (.w4 56226140574385426 252705668752932874 163193778793944514 198515113014929790) (.w4 277047744003645982 18125829694494118 28644504977479017 74382036916441570)) (.seq (.w4 278456738032983726 176564557550788338 65060275379442118 43701015540859834) (.w4 313217342714480014 382036926650978902 161919680937922794 140811931009360250))) (.seq (.seq (.w4 197807091971854490 251574202540566522 74525175395458038 74945004051695682) (.w4 277190100637785774 493373978648266 49469237935932802 72402420170954)) (.seq (.w4 49328496171877750 262411028015819230 176566584579399554 273110474399486406) (.seq (.w4 435940321115837906 352443851479258342 92683931065881166 158681606324816838) (.w4 251579017365892754 74525175234108406 249604406223767618 49609979701832058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 262411028015819230 176566584579399554 273110474399486406 92716698374837714) (.w4 192041458969944889 157144648186530758 18788547075053074 251577462488896742)) (.seq (.w4 276340354162039798 25966266549999498 252705668753063950 163193778793944514) (.w4 198515113014929790 277047744003645982 40643827831346598 168956782994988589))) (.seq (.seq (.w4 55807295381249662 290413630481434142 157138209854789134 40607681312526934) (.w4 74524939010907266 249604406223767618 45670777755603498 56226140574385470)) (.seq (.w4 252705668752932874 163193778793944514 198515113014929790 277047744003645982) (.w4 40643827831346598 24853122499941777 164604971834354910 285767760164749818)))) (.seq (.seq (.seq (.w4 249888028604564978 146299177032948718 278457631257462838 56225419064054314) (.w4 71899946090506 256781614416070006 45674265072316186 252705668753063950)) (.seq (.w4 373733380606465474 277047744003642890 74524857460921698 212026414501136450) (.w4 262695900225412022 2885884222217506 192885085192651610 251857412845283190))) (.seq (.seq (.w4 49609979736818402 163193778784905694 198515113014929790 277047744003645982) (.w4 162345703292340234 195983019231351298 119707092200955170 192041996017800422)) (.seq (.w4 333618806721413662 124349952846536634 212029459444860998 49469237946680658) (.seq (.w4 249599329554210878 362475287842850454 162353640181925898 49609979736822274) (.w4 262411028015819230 176566584579399554 273110474399486406 323103099229115858)))))) (.seq (.seq (.seq (.seq (.w4 159948716347036977 74382036928368078 249604406130843310 163612280449077702) (.w4 190913197168168923 188240748224513522 362475287812713826 74382036928368078)) (.seq (.w4 47222420440161966 49469237946681102 493975165280318 283804857233507714) (.w4 160094281388724766 196548237158454794 424255368640274114 59325801442775610))) (.seq (.seq (.w4 355440534990427666 192048653379348543 158691278689740042 42156570828283438) (.w4 168958569829962982 72411248418564158 74382036859033106 73960520181680482)) (.seq (.w4 249604406223767602 162345703292339538 494520430957058 195984664499783042) (.w4 373733380606467362 307306364024329114 355476166039641682 164171708499043593)))) (.seq (.seq (.seq (.w4 62137493062853899 62175684125596654 36105052054820225 368664267002942866) (.w4 37649530914277802 252705668752932874 163193778793944514 196548237057141118)) (.seq (.w4 362056244907941570 74523057996892758 212026414501136450 278458498921208758) (.w4 98449513420719843 158683410421065294 93110791768186414 296750738755228854))) (.seq (.seq (.w4 83812969013775282 74382036855883962 73960425692399970 74100553293957170) (.w4 278878950498049710 262695019866168610 176564557550788290 4298378661564870)) (.seq (.w4 2753690677487686 78604986214056478 176563612379318342 307305191581620106) (.seq (.w4 362791216898704722 188240464776603565 73960206716446790 249604406223767602) (.w4 75323233606950 117448309652391286 109416370 0))))))))
def a18 : List (Nat × Nat) := [(299,628931877010910541891651215385),(2268,42208120793697646460801814645413478425),(392,628946080155288063656501411865),(128,5152328778414919226914016621518880),(1017,5152316407779238506752940731375651),(464,628931574742562150086938427417),(2504,153542914229055919731777693),(658,5152328787182103494528127147048995),(288,628946384858822861920068198425),(2525,76776087609871738638049315),(2370,4103789045410815985073766966694091274141900812),(441,89464680115602702060511240),(834,76674040861859870218737276626131158624923883498779871227536272859974068723747)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164884054448351609 377107609729435534 283805153417567246 257346952283889234) (.w4 160094281388724766 55207865317529098 424256742971081902 164878917709274402)) (.seq (.w4 118857849175444747 192886588539997302 29774360595862930 40181740633916214) (.w4 24840933389963770 319264583622263318 74524294922312686 249604406223767618))) (.seq (.seq (.w4 162204909969409362 49609979721614050 377107609729435198 373733380606467086) (.w4 307306364024329114 59610781144653394 164181127215781218 317548702553150914)) (.seq (.w4 30194077662251606 3035083760272182 83816860393869754 276340328345307322) (.w4 493373863171978 283804857233507714 160094281388724766 196548237158454794)))) (.seq (.seq (.seq (.w4 117451311750782658 262411027933374326 12007099990611126 194289281676808630) (.w4 38675311002459130 38641084581883645 193313847576174046 188240464561252026)) (.seq (.w4 192608996121321874 164878531318844682 37647654008072054 273112604564455434) (.w4 196544882655173646 373739801713382850 262553801341342214 257347158503661254))) (.seq (.seq (.w4 136449038779225610 73960206637271110 212026414501136434 162209333539707830) (.w4 306180592074723898 306218251244474742 92957280712332517 30197535081173442)) (.seq (.w4 274510740996689742 129419491616693870 435940393998159550 49609979736817850) (.seq (.w4 277612794093709818 74805976076719570 212026414501136458 262836637713767350) (.w4 194997848402499010 192846466027431798 5982247493641966 176563612494921886)))))) (.seq (.seq (.seq (.seq (.w4 307305191581620106 449597719111504294 158692219047979326 141524865667765478) (.w4 492780953343330 163188972833277314 262971946461502918 197392799500016942)) (.seq (.w4 435945741289592258 272546523768626798 198518888457770406 74382036900318066) (.w4 131099257543004018 176563612379580494 307305191581620106 370785765019062786))) (.seq (.seq (.w4 272551450044339690 307305191593547174 355438563602797466 283809985257056555) (.w4 252136160624579014 198769359153599938 74524939270554934 249604406223767618)) (.seq (.w4 373598509963350530 163196626158682114 198515113014929790 273108808031609374) (.w4 277047744141133138 370778894048892326 40602853750253635 18366369269618018)))) (.seq (.seq (.seq (.w4 81215868309926 373733380693362038 307306364024329114 47929449404374914) (.w4 195000244942483126 18412741876325374 30611483961263017 80012090546000350)) (.seq (.w4 159106305490620834 449869900603135206 285773163233608186 198797764918708170) (.w4 356422729550336378 53551174969789382 256783237877536050 74524939007756622))) (.seq (.seq (.w4 73819069728753730 276340319755110782 197811490065684362 278457579908835190) (.w4 45670279539400430 353559606525966 49187754358539646 176566584579402206)) (.seq (.w4 283806523514491334 47926107938823182 195000244942483126 85544523821816830) (.seq (.w4 186548818904814977 194293108498170618 296756245223642342 145459875998797738) (.w4 373589915618445738 377107614024532770 283803203667956254 277047744003644430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338126662718926518 282395656968672758 195000287968826050 83820489589464062) (.w4 176563612379318342 307305191581620106 40327188740671870 59743822042310330)) (.seq (.w4 282395648085532346 356422531981841938 251573416642160522 145454593032526838) (.w4 73960206637271110 249604406223767602 25977467923273206 163196626159075342))) (.seq (.seq (.w4 198515113014929790 273108808031609374 252137161323779538 85510864325907906) (.w4 59744294338071495 352487684847506806 74525175390608366 73819069728753730)) (.seq (.w4 373595280161185454 377107614024532706 160094281388724766 252702821429745162) (.w4 195000244942478930 195982830200232958 40608458468436266 348865889396528630)))) (.seq (.seq (.seq (.w4 192891583649879569 19080183910571654 2895763763037642 74524939112219778) (.w4 249604406223767618 81770065892854 49609979721614710 176566584579402206)) (.seq (.w4 283806523514491334 420736184128969742 252137161323779538 106050548986615234) (.w4 361907729238885507 164029673848374010 192885609039336850 347140081355001882))) (.seq (.seq (.w4 106046936672047018 493442742028670 163193452483249538 278742001321317842) (.w4 252700111278513858 197817855157279742 251716684031797110 74382036916442634)) (.seq (.w4 276340311164914090 160096510326150042 150381486635983390 194290789285038838) (.seq (.w4 41729921750603058 5850396147257854 158963592272609402 276340328345308354) (.w4 160096510326150042 192891574912229918 49609979703918778 252702821295532510)))))) (.seq (.seq (.seq (.seq (.w4 27198119890984530 188202025593144078 158830654712914314 145035022047052538) (.w4 19638035832186770 83816856099161426 278454131121395102 347134901412503282)) (.seq (.w4 74382036916447610 28225483737210542 353559606525966 373733380693362046) (.w4 307306364024329114 262411028015816578 19676518823829074 168961180979505201))) (.seq (.seq (.w4 83814021190189190 176563612379318342 307305191581620106 91833803559567495) (.w4 41453016624212102 145034897639015586 197384471324725814 49609979703919150)) (.seq (.w4 192888439659112926 195982950608605098 278742001321322122 278879341401939650) (.w4 198517909108760450 84515131716997158 276340311164914090 160096510326150042)))) (.seq (.seq (.seq (.w4 164181127287743006 63683912258131126 18940730937771394 172338034629349122) (.w4 409906033245492454 129843654093643058 195982976484974294 272545841040004562)) (.seq (.w4 74382036965859202 131099257543004018 176563612379580494 307305191581620106) (.w4 168933492644320670 105629345793507354 164039792767601582 492587677975290))) (.seq (.seq (.w4 377106243975710074 192886751717957202 195982950608605098 373598256394342426) (.w4 262413544889330046 283810466291195638 251716834325896174 74382036916442634)) (.seq (.w4 249604406130843310 355438469214835142 156997316895281722 163894549847805662) (.seq (.w4 25126583068333586 29906804603170450 74525175390608366 249604406223767618) (.w4 436503198127822238 133946919598762362 0 0))))))))
def a19 : List (Nat × Nat) := [(2491,24848360335554091160043132801244363919447348576264),(2525,139650929770531),(190,747768376060099378441393324046),(3101,1144046808114118691),(951,48323730406962781813759838417912585760065691344913)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163196626237588865 198515113014929790 195984664412889630 277047744003644706) (.w4 198794535102090975 137853583209469158 176563612379318342 307305191581620106)) (.seq (.w4 436503198127822238 188210031511933634 158681610715597390 161078425704530626) (.w4 133916876547629434 74523057971731438 249604406223767618 192604263224645022))) (.seq (.seq (.w4 49609979701833846 176566584579402206 283806523514491334 273109104302562318) (.w4 18053670874715602 357127443520750094 143206280811581346 74382036807648082)) (.seq (.w4 194717932461563566 436503197949699958 160094281326864762 358216463564084714) (.w4 84374845213575746 194293795778005450 193308684835690002 39337341360735298)))) (.seq (.seq (.seq (.w4 197388697828397562 49609979701825246 163192829616138718 277053151295641042) (.w4 251857412930215202 74522898906945034 212026414501136450 194719693349788598)) (.seq (.w4 133960225562634102 172310672733446925 28640991740496082 493373687148178) (.w4 127729859970535838 132789945710619130 265368718506135046 277749395621354802))) (.seq (.seq (.w4 196545883414011602 195000107555303526 164183601186934494 251857588993859458) (.w4 74524436541019658 74945004043831362 276340336935505550 160096510326150042)) (.seq (.w4 436543351627391518 38356710498571665 389495841622656106 25968006091052674) (.seq (.w4 135189896041136142 303926555477741062 435940368286294566 262835284831575618) (.w4 251857412930215202 74524410775279114 212026414501136450 30056831974054838)))))) (.seq (.seq (.seq (.seq (.w4 194723636164892002 65378255558256502 399767668290295274 198797631661608658) (.w4 38355808155145446 301530835489981550 377107614024532706 373734398401388114)) (.seq (.w4 252695979442249410 30057669526100990 251857412930213218 74382036864538122) (.w4 249604406130843310 355438469214835142 319374424593339894 297034863993627018))) (.seq (.seq (.w4 254390769105438750 266911925956156475 347272821412669358 198796265836317982) (.w4 153195494211001490 276340328345309078 262550691759462282 188242449074691370)) (.seq (.w4 387808035507474998 192607707640442998 160094281326864762 186547568786054563) (.w4 137294241077596742 137860206251286886 276340328345309586 436508167306418058)))) (.seq (.seq (.seq (.w4 58062720388767466 163196626159075342 196548237107601282 373734424143142594) (.w4 160094281275479462 192010300341294602 316870483129737938 276340328345308018)) (.seq (.w4 160096510326150042 194710871517241886 43532739646138230 92535566543950330) (.w4 266777579470136058 89727774599225702 418631422307926050 5702138238011630))) (.seq (.seq (.w4 190910959300313206 48068322898945854 98450879186403514 164885368960128362) (.w4 197390072061042082 49469237946686522 49609979680982798 252702821295532510)) (.seq (.w4 160801035272134226 194723636164892002 373736017684932470 307306364024329114) (.seq (.w4 266910860956341670 254248296580845254 63544485673764414 377107614024532070) (.w4 273108808031605278 192604160072422866 355438469335160310 195003195634424770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198515113014926334 165166112481452574 133077618252387858 74382036923651302) (.w4 194717932461563566 48073253443413878 494520793503222 373733380693362050)) (.seq (.w4 307306364024329114 196548237107601282 254390704817774274 161918692984262343) (.w4 186552190270117238 141374863791694526 271418313119566426 165157656708590354))) (.seq (.seq (.w4 137857045150637038 212029459444860998 197817387004664758 278598355971551350) (.w4 49187754358548858 176566584579402206 283806523514491334 277047744003644430)) (.seq (.w4 33184886806222246 161924379523220693 101554336451463794 176563612379318342) (.w4 307305191581620106 103939542481573278 41315400696436066 141376873999831338)))) (.seq (.seq (.seq (.w4 159951001105411206 98455590763828530 33145596571751786 197388388312486594) (.w4 257346127704038458 276340328345307470 355438469161097098 48073253443408346)) (.seq (.w4 63543085920622070 56226750505484302 49469237957690614 176566584579402206) (.w4 283806523514491334 277047744003644430 46760141336286630 59331174344498818))) (.seq (.seq (.w4 186513785638031886 93278651724672134 159951000937108161 347275776456598786) (.w4 275077307524516590 257343503498554126 74382036911722318 278456738032983726)) (.seq (.w4 56224826358701806 149535091058869494 3590234214830002 49609979721615118) (.seq (.w4 198521632762833374 196548237107601282 194723636164894402 252137161413699446) (.w4 192604138504004126 103658101627332239 404269528548705494 91835993771677198)))))) (.seq (.seq (.seq (.seq (.w4 345584959563571054 302098844969539050 4300892207256938 101546949031559334) (.w4 131099240362610510 212029459445123150 262554282269416374 56224826358701806)) (.seq (.w4 141372316734260470 63543085557683730 377107614024533310 283803203667956254) (.w4 277047744003644430 355438469335160310 307308000439380346 91872273335784346))) (.seq (.seq (.w4 257347158623196521 196541369453976566 197814234498932418 98448717810610294) (.w4 192602064048171874 49469237935942010 176566584579402206 283806523514491334)) (.seq (.w4 277047744003644430 79976924482311590 83116926814982562 80434032371894874) (.w4 212029459444860998 277050243679984566 373591977318754686 176564557437670822)))) (.seq (.seq (.seq (.w4 80471815254774214 339954574980617577 302094653246084402 91836367335003626) (.w4 83816856099169934 212029459444860998 28219333325953974 198793211983234622)) (.seq (.w4 47219366524290354 163196626159075342 198515113014929790 273108808031609374) (.w4 252137161323779538 355438469335160310 345581029535819407 132927135688360102))) (.seq (.seq (.w4 73114136849224386 46801281842877014 131099240362610510 212029459445123150) (.w4 262556631648115638 6557614233814358 49609979736819006 176566584579402206)) (.seq (.w4 283806523514491334 277047744003644430 74696531701077414 165157656966272529) (.seq (.w4 276340328345309442 355438469161097098 373734278396843510 176564557550786058) (.w4 18231330117095878 302666755675848870 281908714 0))))))))
def a20 : List (Nat × Nat) := [(2980,4059144004188593265353111251392413099763204108),(3101,139654150996003),(1368,139649520484387),(1806,275402448523987230553126594209393372023928765810819076),(1896,5152276793698497946501042363719708),(235,628917368277761687308177006621),(25,76771955201365478736158733),(332,500950811937534316268104513438458482761740),(2776,628926132879201360886091767839),(571,345768926190928999566170238527062990413840),(530,76771955201365478736158749),(2484,9371851299289874546723),(2150,164569891306638593568226310692203729487322135630510437871246229516)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 387811909758162281 59331174551592594 276340328345307470 355438469161097098) (.w4 197808006766204258 63544416960065654 163196626159075342 198515113014929790)) (.seq (.w4 273108808031609374 252137161323779538 302693431735681126 198656790940558165) (.w4 311954192874284862 133493113578661806 302662035488706482 3591084608530130))) (.seq (.seq (.w4 74525329917549502 249604406223767618 262551662520636830 197808006962683178) (.w4 377107601139249270 160094281388724766 252702821429745162 195000244942478930)) (.seq (.w4 4151933306641406 311955429927748102 349666363752654766 158263980799494318) (.w4 212029459444860998 262556631648115638 436503356755352874 377107614024532154)))) (.seq (.seq (.seq (.w4 273108808031605278 249884253408531922 198521632750113358 252137161413693362) (.w4 192604138504004126 98448740258711727 101552790533379410 276340328345307322)) (.seq (.w4 355438469161097098 436503356755350030 377107614024533774 283803203667956254) (.w4 277047744003644430 373591977366589854 176564557437670822 350403547666387398))) (.seq (.seq (.w4 192038061683180161 192883732384123502 312935868030724878 101549779631679406) (.w4 197817387004662018 23300071123791990 163196626159075342 196548237107601282)) (.seq (.w4 149538613079514818 132932435762286514 198517921940711806 305054250681303982) (.seq (.w4 78609513112340654 176563612379318342 307305191581620106 43840988376508135) (.w4 17673247260478706 44690030546589086 163196626158944266 252702821328431486)))))) (.seq (.seq (.seq (.seq (.w4 195000244942478930 188241383605607422 249884373482414558 276340328345307322) (.w4 160096510326150042 92124124731122206 373732456955057458 305054564296365478)) (.seq (.w4 78609513112340654 176563612379318342 307305191581620106 251850553782731695) (.w4 374900331727756274 158263981017999277 262694534345984070 380484209190605390))) (.seq (.seq (.w4 22730433669694494 57777637413160154 362049987139011982 190912316711045322) (.w4 55100361182355086 73114716767322658 188245700047738346 257064652724701358)) (.seq (.w4 78604445133905026 212029459444860998 192610099935517622 278739093540246030) (.w4 23305375348098390 494520441045794 14004743795836290 377107609729433950)))) (.seq (.seq (.seq (.w4 160094281388724766 252702821429745162 195000244942478930 12357340465404926) (.w4 5851392594089265 319828302555845314 46803601058239718 12320596927653262)) (.seq (.w4 47219366753669534 377107614024532154 196544882757141846 252700111277205886) (.w4 198518888278203390 249604406130843310 355438469214835142 47258489784571382))) (.seq (.seq (.w4 158692219031978165 378095160167040382 126316214563836706 409901884180992542) (.w4 197393714352434594 274516835891877330 262835284831575618 198518888309267746)) (.seq (.w4 276340328345308730 160096510326150042 197817387004666398 36208630700257398) (.seq (.w4 357368774484754734 74523599011652302 36067540998752322 352992805586070) (.w4 373733380693362046 273108808031606282 302239501019846098 83818891856908770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 176563612379318342 307305191581620106 30474822364632426 197817387004659006) (.w4 128149177763049590 132930115239253346 149543668289179570 212029459615257166)) (.seq (.w4 262694534456089526 192037202836138362 355438468972610398 353920744101366) (.w4 373733380693362046 307306364024329114 196548237107601282 128149177763045058))) (.seq (.seq (.w4 41306777136566427 40049829426434550 190914966541895318 251999696639038694) (.w4 74523057971731602 249604406223767618 168956306255844706 47218327318496098)) (.seq (.w4 436503357041612190 353920402392110 373733380693362046 307306364024329114) (.w4 196548237107601282 128149177763045058 19493669049375735 64111825380250806)))) (.seq (.seq (.seq (.w4 75088464550630926 73819069738322002 277331679892280674 30334789483044590) (.w4 49469237946680662 45675338902085694 163196626159075342 252702821328431486)) (.seq (.w4 195000244942478930 158264337356758014 176563612379318342 307305191581620106) (.w4 197810450495112054 355440212866707574 68469924376777107 59329714154178474))) (.seq (.seq (.w4 256783401084457550 436503356754559862 493975257159070 353920402392450) (.w4 373733380693362046 307306364024329114 196548237107601282 128149177763045058)) (.seq (.w4 193269833808942570 77338116917232738 101547039302028086 212029459444860998) (.seq (.w4 168960270510398390 98446798848852834 194711756128589162 141384128078227318) (.w4 195003191170373138 176564557322198014 186515430745117126 362047581868982470)))))) (.seq (.seq (.seq (.seq (.w4 190920777521238430 52152458600842738 74382036859031994 192606870136233646) (.w4 278457631217750498 29490390091502274 48072699394590014 14005096337315318)) (.seq (.w4 163196626158944266 198515113014929790 273108808031609374 252137161323779538) (.w4 100705358946045498 77348463491844911 74523057912481314 212026414501136450))) (.seq (.seq (.w4 192608631024458678 168963049386090218 47218353087513442 197817387004661306) (.w4 68054261647618166 117870513482275831 141378492990690678 192039307253847570)) (.seq (.w4 29485429723829610 252132651531702754 197812417695911482 101552944969625718) (.w4 212029459444860998 249602821409674138 44967854766988215 638998961521170)))) (.seq (.seq (.seq (.w4 383442600694846282 58760854475181046 270570791434257690 273243300409051190) (.w4 185990180890549842 350796163576173710 262131524285442426 314340244794839454)) (.seq (.w4 160516012701851522 162631932638202478 277331675691949814 149677794826493682) (.w4 2474637785240662 257490962402443578 186274404771901194 283805127708972174))) (.seq (.seq (.w4 252842609679735734 163196350404858414 98453855558641722 96905756140966446) (.w4 114634672271592146 101403617434470450 160519766529084222 319974400177015406)) (.seq (.w4 278739050590573070 163190115337019083 273389046141495674 283802829854152214) (.seq (.w4 162631932638337974 333342768189251266 191052585851094514 60741508559603966) (.w4 312093238354709346 47686487208430394 0 0))))))))
def a21 : List (Nat × Nat) := [(2489,35352903391988726330986012210958783209183722832000),(257,777463219122592087540249124893),(828,4315538603214283363391506585286526754041995433),(1773,17046683683),(1858,40376815245806062844603335311851426606006009233437),(1970,12756542098639494618221421343496714030849773200169421853065245),(814,9372081007059924910157),(338,217902148342528271966251757069200871070683198850711199706404842261697181121384639505526080108109901727970363564486076775607737080801177732839609522194718732)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 103094417275290953 2462912583108790 382315652781901086 48064826629106346) (.w4 96906095371165274 261990834133210618 159671587771719554 252839860900663762)) (.seq (.w4 340097806896173534 52144766347814339 18649944464364074 151930759443977386) (.w4 107734553883382602 384295379323003746 137856533905476626 73965884769371478))) (.seq (.seq (.w4 261707009799424070 373591899953503490 249606596549617394 319974400067047890) (.w4 277050243679982094 163892402484485870 30478476540088242 76918752000410130)) (.seq (.w4 495667440058554 73959064201267918 138562489350555718 272124285450915690) (.w4 212172860070370906 259879707546946282 283805608633245422 252978502358864346)))) (.seq (.seq (.seq (.w4 277046708960173070 282785262891502870 73961362004839078 160521810804281206) (.w4 162631932638336906 423945002519437046 24286281295798386 382326317175078918)) (.seq (.w4 377814789131272194 2463045959098346 384285986208285982 29486370064632526) (.w4 273109435087127894 196686681027840706 260020505060384026 159671587771719554))) (.seq (.seq (.w4 252842609595584978 375663617263736714 186126584985749530 183178184095893194) (.w4 185145841898687618 350515148205132534 74241299361631254 249606596490496726)) (.seq (.w4 212025989129507290 141375804357155862 72983853485293699 273383470982825114) (.seq (.w4 180360651335865430 276341071477675174 74241299361638122 111115685266655898) (.w4 283797284945076070 93947172037139382 117875366898766350 131202664311099950)))))) (.seq (.seq (.seq (.seq (.w4 163188229789257182 259874789805460278 278594855525482626 114634281558802502) (.w4 277190495835332338 159671587803569910 277222630820612718 107597097748602957)) (.seq (.w4 431016669381206642 109005009542390318 74522783117806562 101545201155508278) (.w4 212164845589302078 319969546816260858 267193718848689578 269728040653131698))) (.seq (.seq (.w4 265509378675779306 375138045387802694 141374640597966510 212023893247729538) (.w4 195137490737372182 252137564902462562 422432451243713071 290951022216416342)) (.seq (.w4 375138736691808902 268324051140288822 266066689513267827 391188832171793798) (.seq (.w4 268325489896268406 160519581870270738 144470079196172546 73960868083599714) (.w4 75086372862625842 93945870605813842 74382036875547098 81989015628521134))))) (.seq (.seq (.seq (.w4 310258789183335270 276906001363967434 265506256217123050 117877411193229778) (.w4 137855468733009374 97322552451205910 75086372862626834 73961366610577490)) (.seq (.w4 74522899107481650 134943193330812994 107737981409898213 431011876029146822) (.w4 144471147774447074 268466764489630174 153195855003460486 74382036873971898))) (.seq (.seq (.w4 73819069764153306 69455880322784942 163900532656515698 273109439172249290) (.w4 303931056644760670 361203663813420134 283800141114054246 307869597594491830)) (.seq (.w4 125047528363331842 276340311164921542 117873601705351050 277190177920718622) (.seq (.w4 98204455227822606 62840188613760613 63267851181426714 213573796174998) (.w4 382316344292616814 384292287117722910 273250176660610502 163893648049512018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 350509800876219854 160800197834779618 252837764870508986 101548439519044486) (.w4 74382036854180722 139121260018469582 212029459445385302 252137165531716630)) (.seq (.w4 94795260514962291 310264673173965910 349243223508721974 125049504078704602) (.w4 99855827206605842 74944986803275862 160519538706810930 319974400177015406))) (.seq (.seq (.w4 117873249464160782 277191878791599902 67776543605756346 11189774986183690) (.w4 300123546819952646 201748089391350538 249606596549348074 272405713266482190)) (.seq (.w4 38499423466495586 297555088614823626 323208622117163142 170653363720235486) (.w4 201748089693209746 252699067574591362 195137490737372178 277753905347105890)))) (.seq (.seq (.seq (.w4 252982110236514058 365320188184172234 97041798991650893 431016626434156966) (.w4 109005009676737990 107035088380299626 101544354922825798 319971578280348482)) (.seq (.w4 162622745806676307 365293310344987691 93947146267329306 277610298747458062) (.w4 76921380553432790 252982110016836338 27979270508846006 323212723854969669))) (.seq (.seq (.w4 76913890029023034 277613171933778674 103096685138089738 207805256070537774) (.w4 319975138895664226 283804865623694334 277222540478061494 308294326688221889)) (.seq (.w4 88457576879562534 160520616924089878 76639587798031578 306323635916607330) (.seq (.w4 290314416936783562 163327429669099277 57209799766901118 253262945248281078) (.w4 374436956347767754 367397620975474574 207521827028409946 164038401295326930)))))) (.seq (.seq (.seq (.seq (.w4 267476593932051162 159674297927934522 207944477567687894 271559312548240686) (.w4 140108157651978370 351357475964030982 14014678315373090 57211526331039746)) (.seq (.w4 250168524386802838 273393783339942206 265369006310235734 283802142581268538) (.w4 207947569944009654 370253434823318830 43565891481043225 29486735063848846))) (.seq (.seq (.w4 201753526932151898 410612344752903946 133216607891824342 370219474573528598) (.w4 283801549948650566 259876722347416502 262974338704809182 125752083572004614)) (.seq (.w4 391008332714937986 280563140211705954 391015226157899570 160514062644611170) (.seq (.w4 5559132943190115 48490539740766142 273393916653939454 260020127125280522) (.w4 371801547161020758 265370110183679833 127026928655343774 18940490345026094))))) (.seq (.seq (.seq (.w4 128427362772124514 130678986403810002 101825829899536470 117870711051062082) (.w4 262835284721864646 207383035099289374 259738965659033126 207486647858041306)) (.seq (.w4 262835692974579418 73825473637061730 267793253412052410 18938097804443805) (.w4 185989699725493090 212028884107331162 252421011413605998 163756239111921274))) (.seq (.seq (.w4 73824430031183294 276347028596628927 252561753140177578 268148430920555446) (.w4 183600078963285730 73825142924580630 427918334746529634 272551969580712474)) (.seq (.w4 196123645179663046 267902297435381634 165168904335766090 30470244194788094) (.seq (.w4 185153654432142342 124906816832740718 270577367057636686 366836599509556678) (.w4 75264279162461490 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2416,9736740157810983019265624619597920),(1979,579416693402031236969483485261),(2187,2832514538872666267699035673553555942420357172),(2665,21897191567618666964588006402671123034670152549560744190033972),(2204,807863778169665166393802556121398581600824227134150064305150864944244886013558836),(958,852704586464421071218329305566950691613716079797970591065346212413492),(2481,735043811920067037331214726556187018543156),(2132,176492115917204041931903373899810509139769930809469677814477373492),(266,282284483952562155971879772167),(1969,2832521341362986777002260736451014325701083165),(2062,626194993955319094486986004499192775491660),(2630,8600712286761953570989928275378310),(536,70457035055629803732120254082551251078),(1025,23204014854307878391548354076419222602705139146781),(1902,1332100257731485215187773521992),(1939,1332100257694420590254514339913),(1976,1332100257694591740235299668044),(3218,5152326310998686538101662130118685),(1903,89395735042846590438315830067256107037),(534,1963377056373583273529905393118169657731099805724743524177487131490521323809464435594263550216382253688397835)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117870513536960601 379506963379330626 284232527530531766 272549727773860318) (.w4 312202516107039162 183600078973247934 452975187844077334 321385352643808062)) (.seq (.w4 75649370110365566 93946678215641142 340807057269893667 44543417212142358) (.w4 38492959383946478 205271783630242330 159674297857151730 429887908022555138))) (.seq (.seq (.w4 367126960460071750 75510556935265858 146165401715282474 263957808854274646) (.w4 98730352662094302 141373888983273942 249606596509510178 93947223575695834)) (.seq (.w4 78322720908980810 139551027409391862 267896066180321746 272544581207822342) (.w4 208227520162769202 283810968693707950 75086556445645750 276342394224976570)))) (.seq (.seq (.seq (.w4 272543053372659562 389461500349454218 138564546408293838 101263730349377622) (.w4 202738019317523130 77622409562754662 160800197834778810 94789658834350182)) (.seq (.w4 65949392631830194 431017184718554914 97323789406110534 64670909970192202) (.w4 75409034250294 117879266951628850 209916335660932782 129699360299358022))) (.seq (.seq (.w4 274235369505101706 252561740292758534 160516012701851522 267761559760112238) (.w4 142084040153827382 252278276705159326 453391820114727386 198938394872192578)) (.seq (.w4 144328684692641222 98454502902046406 75094146744257186 73819099781859382) (.seq (.w4 373596096139167810 262413557665698266 82931956496015054 101263172028931318) (.w4 252309479596691930 350793169892747465 319970667782023226 163196213059755298)))))) (.seq (.seq (.seq (.seq (.w4 322923668274883038 209769413292654594 30470243947193110 252274900826655874) (.w4 253268167757597390 273384961477123098 209916335575735890 319972664984540998)) (.seq (.w4 262413544889327346 93950732549693174 160515978342113154 163753048110571207) (.w4 273389046141364606 277047954392292374 193451295133211938 203405260777002658))) (.seq (.seq (.w4 272545840823609650 203863781787506318 193486479505298810 41171550345565897) (.w4 365437048830657698 249606596577797070 208086533562503610 422566037537596367)) (.seq (.w4 309839844859914454 159674298006315982 163185695679910418 322541493530334882) (.seq (.w4 13723513957712253 322507593517563906 100139591440601654 163616682791211422) (.w4 140390684914688674 158123217611067062 163750342005690614 73962530263338698))))) (.seq (.seq (.seq (.w4 307591056104425538 162204828227280318 277894196148769250 18935546720226582) (.w4 366839880868238066 279304361729040258 293793426346545034 73959841617481614)) (.seq (.w4 98871154610998094 277612716782064174 140143217424797638 205265641840387201) (.w4 344742699078320314 73959047050240574 138560122665764934 268183971024408426))) (.seq (.seq (.w4 307584136708034446 201750786724790810 371060729761960690 249606596658274006) (.w4 262972912733065690 73121999963269306 255094478027687967 273112226912480578)) (.seq (.w4 308574675613618726 407653902707530866 372891833396954434 13864032077809434) (.seq (.w4 47500403461654098 6825770332913686 273253505221198002 18930671856975994) (.w4 207804109392385802 382494181850554242 272543396815253369 283808340387244662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 208758267477826486 202459194220949502 283806532112683786 301082059837610934) (.w4 41459364677093058 205266475121841834 73966636134115014 397374551445012654)) (.seq (.w4 37517770096061098 117869139016362318 207805256119686758 162629862463969162) (.w4 249606596686191638 105065450734817722 307622868863355778 183597729770443781))) (.seq (.seq (.w4 159674297927934502 193452136779025322 195140222460404263 193452136780341798) (.w4 390194688964469287 273241964989325342 252983347167960658 48906360972969002)) (.seq (.w4 169101982989227478 249606596641887738 373558520670395682 257487569482617998) (.seq (.w4 277049363216280050 377846709411716110 185151674448292221 49199282274377310) (.w4 289297634722655058 18940545964779738 249606596445274190 252983643583225538))))) (.seq (.seq (.seq (.w4 163198046718893070 212173165034410542 283802254292360794 262414811904678838) (.w4 163196522115865622 210762731983677762 283808374506067110 262414811904678838)) (.seq (.w4 423666254743280662 373599068277379614 367964354668342090 249606596555637274) (.w4 262414811904676282 163196247424734714 257484232488462430 775793559808358))) (.seq (.seq (.w4 5840792604180482 273250176619849838 208784641705182562 184441712095860550) (.w4 277051510619973850 105063698587131170 249606596657877474 362301939560027514)) (.seq (.w4 116885454121928758 209916335563681006 160519766463550586 307625420060166766) (.seq (.w4 283805488581515109 210798028071705526 207100864242059441 74242346375290562) (.w4 112240537203450450 197958764359527662 117868228661942158 307589501111046806)))))) (.seq (.seq (.seq (.seq (.w4 193446544784560570 319975138865131290 305060971230240034 97462976375752886) (.w4 194854649760787694 193448632231335446 262413506126090682 151928959915168263)) (.seq (.w4 350510019827019494 74523083608362446 112241121319127102 198938386262723862) (.w4 261990774064618782 93947172037139678 97715006133835130 413991672277307438))) (.seq (.seq (.w4 160517146413705674 117875654762105454 141380351728391546 138558323207768898) (.w4 76925387633527506 117873687710342146 105068539015269562 277050252308189702)) (.seq (.w4 278879341401939238 93947172036088282 268148113282372986 162378971843078430) (.seq (.w4 139263028346424353 286479341854989694 109014076175719811 101544397872761194) (.w4 259874639210422158 363991004269321526 96765697089667614 74241999619825098))))) (.seq (.seq (.seq (.w4 273388904318177798 207384409582016398 160515978342113154 208224711250479726) (.w4 97014424035728934 281022478545395494 257480942261569105 51582512363675578)) (.seq (.w4 367401563658323434 146023483102266714 277605269259228938 75373023349124838) (.w4 159674297927934010 207947569944005230 262833163045903910 354414403922629134))) (.seq (.seq (.w4 293797605407792898 262835190402588370 127019571189714886 12887360794698851) (.w4 250344446244360634 170646607732869437 159948698846958906 352271108217802)) (.seq (.w4 51588018515674714 273250176958011278 268180281560733450 84797663305867058) (.seq (.w4 130678986411150034 74241299362549238 101404459273750582 142076850629446462) (.w4 104923223144340786 208227417280023830 283805432601581330 10347))))))))
def a23 : List (Nat × Nat) := [(1323,23203635748445150709373717239324693014680261591113),(921,190084092651658478433430546040406729194391807789203529),(556,344399155990912633708861740941222142427274),(1792,10953016225854252302140295923982472),(2574,162607939058948668549644367),(1374,139650057355316),(519,106389641527147773028737041),(2717,190087289753418236506511814946256856179705873929994269),(2684,384643666473037105619484970864563578495580480441778187),(1189,76774205866308896761159696),(2614,345766765708742203348611215357681070309405),(1969,5152326302838658535565906172870685),(1406,2832539039369136655264651842499840462710898740),(1865,5152326311301287040476787520208925),(1153,10993665238888866290335673067257995),(1888,2698708711537573171873576812684538014237737012),(2019,2553691248147596350428876334911650576978747444),(1996,15643879407186504655012),(2328,89399913251424080782567217181379281035),(1778,430164103195316624755105671543931063738373),(2586,104501592651360414880724013791814081570149660924388551642591805469)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159671587771721833 262554243645114990 101265345256925291 77628203473247918) (.w4 376159324070809542 87049106634125401 212029459444336694 75376403507518486)) (.seq (.w4 170649906297638006 18794057674200814 159953054332027422 119702033832520131) (.w4 387145459703156142 74101610161839789 17533630723459134 159953028320529526))) (.seq (.seq (.w4 17560598942652298 206960801311430397 272545763588904030 202738787081493502) (.w4 183454517985613646 376133842112683006 277187356136382338 210871421641235750)) (.seq (.w4 272546807197144706 343619070240070654 74243232418303482 73819074012055606) (.w4 157282576650930242 210478564038348502 212029343498965458 186307686316579850)))) (.seq (.seq (.seq (.w4 441144756160373441 133635045237000262 413984989374516250 186277389873787154) (.w4 262979191956515010 193447244812458934 210903787266314662 184441278536132803)) (.seq (.w4 210906329917626158 422854101202572382 96759323483351235 263116923209199334) (.w4 280995549086288882 84515831828516322 74522757184030906 212029459444860978))) (.seq (.seq (.w4 160517434339172910 117873249476086382 193447103078536990 263152090286689267) (.w4 5568985828369193 165164069116907926 294497843713216566 163751072282252902)) (.seq (.w4 49049306186456518 263961592737630290 280992203207018654 139545882182887718) (.seq (.w4 263110991579908814 107601835145498566 206535861294271606 207945242023368478) (.w4 364028992273068134 160515978342113154 262554243645114990 428344095932459115)))))) (.seq (.seq (.seq (.seq (.w4 75790111874289926 101404463543027790 142084049071705814 104925799968347630) (.w4 117875963936583782 262129643179808162 277190495916334358 277223571207950802)) (.seq (.w4 137021008137888821 131804860605599554 262831337644166914 196120784668008898) (.w4 272545840728053206 197529392232467734 262131752012289450 93947180719480034))) (.seq (.seq (.w4 157001323935533998 125335166795322526 73820650454716450 101544354922825798) (.w4 125789140391234370 137434338610586677 339401516571107090 137716067254216230)) (.seq (.w4 75790111861444258 125929658874006446 185148397494934981 74102954358411498) (.seq (.w4 156996510177759078 185714438561435582 263679739713886046 129693433364286246) (.w4 283805166364862650 105204139586034614 212028720895041062 210898723467631626))))) (.seq (.seq (.seq (.w4 157006430644575458 252559811789264686 272545840830418198 153056452320271586) (.w4 264243377138116070 129870308674571882 350517372816134325 74522757242884302)) (.seq (.w4 403998086505506842 207525769751502510 252985030757125738 105204139586033414) (.w4 117871973848127254 361244302786368890 152351765219321245 73960524538251978))) (.seq (.seq (.w4 138841760726976582 77203207781686966 100424884803804614 369235287253790598) (.w4 160516012834498818 141796230158944878 262976017989569814 392063536378614286)) (.seq (.w4 152780098015662313 419583192497589054 313072800101107858 105209933540436870) (.seq (.w4 141798622496496866 133634220337074542 392067775583950606 126454890566197973) (.w4 141796230297620450 314205716920245978 133642209083596758 157003691538846222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207945242023761678 260194335271755330 282816215857964785 145314448260925502) (.w4 160803822817447390 277472468868207058 368423568406683378 273390291531532465)) (.seq (.w4 156999091578934430 93946600766515430 210516553094990766 114673876710790989) (.w4 262129600194619293 114635011554744158 193446544784825570 148832871664159662))) (.seq (.seq (.w4 261990834040284906 262022917505490142 341080208665288549 101412628275595326) (.w4 105206171105561406 277471975108321014 320009872412450546 258183259592394141)) (.seq (.w4 56939981669604502 70375232439714 252842609496229434 47929453718341066) (.w4 314342769110779166 163748082993278286 275213784518559298 47932799286452618)))) (.seq (.seq (.seq (.w4 185147886370496090 197949667767948410 319969761508400366 117875641922294358) (.w4 277050252116955070 249606596659453218 105207176065651162 278911390446722274)) (.seq (.w4 431013203201173437 100420314784147142 153197375638538294 276340332639619910) (.w4 273389046169675898 207942506085422858 208224711227807146 252982105867100718))) (.seq (.seq (.w4 10497047550334726 81990567228943286 391186078886462618 106893586625140326) (.w4 356567895124812250 107174520201355742 97323291385204594 145454975299553634)) (.seq (.w4 73959841590347962 74382015375935558 276346255480395502 303933895792987122) (.seq (.w4 249606596597328514 164173147206652378 117873249464162070 252982105867100718) (.w4 141805348373206790 260166551145748254 382916394341305262 352342459085947641)))))) (.seq (.seq (.seq (.seq (.w4 75087889015841242 206534534121457734 207944649224560302 193453073156347306) (.w4 130118136854419338 435940724716809434 284187458035719394 107033447713548710)) (.seq (.w4 83670693901961526 260859200356158278 162351995266992882 183594920599817202) (.w4 277754175925325078 207945542670688814 403992168092997034 260166551079948222))) (.seq (.seq (.w4 375144447945051054 97463298505386862 74529659190578146 101555019326359614) (.w4 100991210404907842 28226935397617266 268599010502574266 264380352156871134)) (.seq (.w4 93947172037140354 117873249464162070 212026929926577166 277753905285372950) (.seq (.w4 278877687712263386 277185694046171238 273672359269568954 260578523431938690) (.w4 297591693407095606 277613172255435026 160798909367004378 195138873516821102))))) (.seq (.seq (.seq (.w4 208224711188878434 277190422968868598 10318417516892602 49892966791577622) (.w4 161640439553660094 428056036743386906 145179156959401866 73965983553358542)) (.seq (.w4 369506857838252574 170653479880039734 283799514014883142 207942849620546002) (.w4 141806323350181290 370180382756642098 75790111993961686 74243008818650850))) (.seq (.seq (.w4 101263717739464758 93947180648309434 435940325346446254 183632201011236798) (.w4 273957239951532825 34701925164067586 56508148397976066 37367201216006026)) (.seq (.w4 633342320247694 44967004108161026 29345104474473710 206537278571611282) (.seq (.w4 348400297448510038 263959509678493718 314482760377900358 101265053272705830) (.w4 267759228622800950 98448886275317226 91720442 0))))))))
def a24 : List (Nat × Nat) := [(1303,9371810769641805520960),(1498,9372080985619448168521),(1869,1332100256440041993242264830024),(1969,628946081889484684517322424349),(894,407092240724688110015069227990058968142936843526127712),(922,23112693358535343283797208877788637362340557504658),(2224,6021549694788617886463973652203869899234549884),(2617,5192893616967802976975599298707618),(814,1144052857307119740),(1848,5152328778718737241435548263645236),(1861,321265106123320749868571306980633765707912),(2273,8701750478399541960318473771188386),(327,58656607384417002949351253129667256331),(1981,628934294862743441882869039133),(2187,628935201557108152854750068765),(1304,2832539046016453093183775394322668711393894429),(699,17363413829395181647876366799874971002754859117742541260567798890328123677592423775258608001574256669)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249606596549348077 105206282712453594 163753030645911486 435940724871468130) (.w4 277187356198510326 43284415347791226 19079806258062106 316209586314741226)) (.seq (.w4 205271461552662929 405856604986617102 17812674706347321 170648188590952898) (.w4 14004627785327386 257480980850607678 367401688062827550 327713574819143258))) (.seq (.seq (.w4 128434320532114970 75085788892301642 101404467837732926 163753077874821950) (.w4 117877041890006114 207945594211078078 105209212198657782 160800197834776262)) (.seq (.w4 277223571207950778 74246994513699045 75367465565365810 191197579608656062) (.w4 19211210491369198 259874639288537538 105065386475722518 283481060616374410)))) (.seq (.seq (.seq (.w4 207800097772471642 100419206698309322 250162511346475238 273389046029031174) (.w4 374438351138430502 311668165275626898 159674297927927938 207383035147918554)) (.seq (.w4 271561326953176086 410463047604012523 116047424516325766 73960640592679418) (.w4 406666807389128170 212169484092506646 159674297927933530 76916243832179310))) (.seq (.seq (.w4 254528727942366670 439175874462653511 262832222605352310 67489889211490002) (.w4 161922021745689274 100841496737550898 193446544784826242 426266383862800070)) (.seq (.w4 385130230748095565 39197450301807678 252983402815754830 57209799818681362) (.seq (.w4 69631609678137134 311528265204180005 76495693331371722 426226573781960834) (.w4 127167764722417666 249606596552231674 212164175391429018 207530829218520086)))))) (.seq (.seq (.seq (.seq (.w4 52288957118749766 164881898459042346 426266955144306374 160796121738316601) (.w4 101123478375399931 160800197834778094 260021591514221382 271559329854463698)) (.seq (.w4 69606131176545498 107321213706928446 111114504178181830 268183395235860342) (.w4 205267750737226014 297591693407093242 277758835907833682 163192889684598482))) (.seq (.seq (.w4 159671587771719554 259876803982461550 105068822390316254 277184079048542346) (.w4 112238896627489863 277746934607839234 273390922887408094 252846131514902394)) (.seq (.w4 283804865623694350 271559329837946234 383159587339600986 69172477728467298) (.seq (.w4 164876022806808482 191194431625266883 323779109712761282 277745852407026182) (.w4 410472483540762626 141940098592999106 98311292848772870 370355702246088162))))) (.seq (.seq (.seq (.w4 249606596493249338 260017541439361498 39203162298980118 105062882273466058) (.w4 277190770635377262 346292456604081635 13724016372294614 158545812335165534)) (.seq (.w4 72691499047263782 318981541032525919 253126253730529690 346293443396735418) (.w4 785564554297754 318987992328642146 71870189209466 271557822215815262))) (.seq (.seq (.w4 72691499035067854 377106102241362467 59041431761781434 252701876593563534) (.w4 116888786961505302 17809556523261410 93947180709781378 158971280494892410)) (.seq (.w4 269203402666609578 252702344647087877 273670379387428566 271559329837948506) (.seq (.w4 249609534309860726 277751765142708098 377114125448846790 212169484135110406) (.w4 49199350891872802 207947574229540738 280990578841853478 78746050301599686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206537145540353330 323775961625728314 159674401124852102 207944477567814254) (.w4 52287183265144358 286163868779872646 126601555121085842 259878101127344322)) (.seq (.w4 271559329743445214 326981773414309590 67344982038611970 252701876593559182) (.w4 212170106862907586 193452338582462998 163615617506021818 83670775695082958))) (.seq (.seq (.w4 128426052717316818 69174449158948950 73961778879987714 69215431892732734) (.w4 273388904455677421 368105375609068678 283804865623694354 116040406601506014)) (.seq (.w4 7541461530544882 204140244441826802 357678626313406 112241580893214310) (.w4 410603132105590974 377109972248633138 163755792490372550 273109439469655950)))) (.seq (.seq (.seq (.w4 207390091781936906 128425069291843386 76634700012128978 101825829899536470) (.w4 254672699398228802 159675341493044686 277187515050166894 271559329837948122)) (.seq (.w4 411173889325108138 112666516457592122 280994926348273854 44406549612798534) (.w4 163748070139174342 259880433391839794 162208242662579422 98590152038351986))) (.seq (.seq (.w4 73961778621778050 101403626046032702 93945479741899258 191194281313602259) (.w4 351845881425290 127023440936633938 163186700708680238 73959824387279570)) (.seq (.w4 283797688676191046 259874639287491510 76916243772939486 273250120974402674) (.seq (.w4 97504238229724190 78745435868956977 407373351088883782 207947574239105566) (.w4 212165743130910246 159679206963748442 191169126679518134 283802026584648978)))))) (.seq (.seq (.seq (.seq (.w4 296429918811001274 137856559870975222 280421719827745102 160804063306260254) (.w4 105065386464976090 376300839022037130 78748781658838329 44088426883123394)) (.seq (.w4 161638261721596742 141942332096452370 73967112966582370 84093198424541270) (.w4 326865224111556938 51873247300488894 49469237929379062 410465882362161630))) (.seq (.seq (.w4 212169488285112010 283805479907168786 259879698697755574 105065386416479454) (.w4 422847005832841354 130401308352385466 162806376987825926 15985123164881369)) (.seq (.w4 275783460252751758 365538859039792678 415540218578279514 159679069569883750) (.seq (.w4 405992794149821990 141515541146971533 368952076966498774 275787497417415746) (.w4 283802082371895598 259876803951008694 40044765458538022 131210292299898158))))) (.seq (.seq (.seq (.w4 409760309297483230 191199645570236922 75369806330401982 126606129053245986) (.w4 162769238470756550 93948602356272762 158969339153685722 422852121059462058)) (.seq (.w4 24527487959765434 397935250709093486 159949893188130106 307452487542706614) (.w4 83673434140117118 73959816044152962 425382148877390366 249606596491543034))) (.seq (.seq (.w4 105065386370468462 159679584805652618 273806383706086414 273388904180549830) (.w4 277186462838626190 271560755718329722 59039378535395131 41319215679866746)) (.seq (.w4 283802026584642874 252842609481423798 159991691705261626 67344689916871353) (.seq (.w4 17663815750986238 272264387367470194 121077734300524086 90715823328397690) (.w4 265368688371641434 191201354902347454 289250874 0))))))))
def a25 : List (Nat × Nat) := [(1969,76773172880156070678790173),(378,5999246221515049093986988508229734948638679069),(126,1059733197588866582563605545099),(2266,56162479252621611846798736946257698821),(2700,155364751625791170801549402),(1809,42207045776470145357582807811603464221),(368,23203568786313875999126944113465276515341662658565),(1959,26255336187188191894773806541507346457),(2884,852161815529331420724455740032217650300105070291471015961),(926,2832466896184218569708522251926202932854882333),(3022,42207045811133676268863814422548086813),(1136,190085919528677914321012759687034094233684522901413895),(1934,20771499819496540076017621934209736711),(2206,5451936540757104601323475124229357600502585026086105187230477332569511133232442219951880837795484858938345435469440165005999298710839303)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 121811068701450873 73959833022434950 83530261356021846 159950683182008662) (.seq (.w4 79028066509985482 273388904318050006 130401003316385678 254670822797021698) (.w4 283801996531927178 277187356136381366 271559329837948122 49189914719064487))) (.seq (.w4 39206624345130874 212170115495042062 287880075740683286 24558693912741386) (.seq (.w4 368103880870789438 383722250443365414 39206752860577338 2745981133722126) (.w4 252982110236778074 19071418235651539 2750855734963954 249606596635333134)))) (.seq (.seq (.w4 2790927983907258 255233776719047257 101545162460172226 163189355084449862) (.seq (.w4 257484232407588294 283798646412618282 262974342955867062 207525902952898146) (.w4 369799017479642714 129554693089331414 207799225978916802 165157652358039086))) (.seq (.seq (.w4 253407509550537806 70787545761334 207947574084568658 207379045126046810) (.w4 422846365780349482 206535831229501882 271561326948850606 101406031272248915)) (.seq (.w4 141937710868926478 72415788061495162 165193829009000450 131240793941674833) (.w4 163185459445039902 381610676815342122 165167844366811138 277606433335352478))))) (.seq (.seq (.seq (.w4 273390922949138186 160800197834775470 207947569855662702 77202533250830838) (.seq (.w4 277184078898730758 170649077665038878 206535831229501862 4827868764642854) (.w4 318983207683294702 158822412404066314 31597299160655430 774217293037754))) (.seq (.w4 14144557813923854 212172877225066886 160800197834775470 372325863966839250) (.seq (.w4 19078388658934314 158968200893902578 19113401375984550 419336922432216437) (.w4 73960567478488706 141945067897039102 207523768357686798 19074901141816690)))) (.seq (.seq (.w4 422852086725807354 259735907580318170 262833605559917786 2750709729140018) (.seq (.w4 271561442867745522 265368658343532271 143063644909937366 101834840740661334) (.w4 277612721172056894 318991611699105730 70392429217142 289709474883643918))) (.seq (.seq (.w4 201752169610281794 283800162574606294 207377885393525686 72692508333514278) (.w4 303079678290337835 286758974195172194 249606596531523522 18935520971657658)) (.seq (.w4 72692508568785650 76493253903159223 79772723642670 138564155598645810) (.w4 101262879948344962 126602212097592114 164878840398421714 39201736468798682)))))) (.seq (.seq (.seq (.seq (.w4 18935520890002734 72692508568785650 775789471374639 417638679243988622) (.seq (.w4 48349802252411270 260017382631218778 52284554633619798 63685080421861394) (.w4 41176236172574906 103659501880804722 207525447581371310 18936809572599826))) (.seq (.w4 154572968764314354 103659501880804498 100804724054363054 141936864807160570) (.seq (.w4 260020440635478490 259770082575452306 207944554663450386 268152945115338502) (.w4 102953864405127014 79731925647297402 201753024460557034 162060474157565070)))) (.seq (.seq (.w4 277753720602303710 163186730686252183 67344677298974086 41315320145056302) (.seq (.w4 283805071824193550 260020440547138486 262969193290995478 207380552535179802) (.w4 271559321199128250 372751027175861947 163750122897867438 70375539410866))) (.seq (.seq (.w4 44404037000823954 103654657163335270 249606596791700398 420911221008309798) (.w4 130263813411113777 29350108029194178 417648179743884130 364163248549597306)) (.seq (.w4 273109439509763982 18937213228625594 207384714309867246 249606596436230222) (.w4 193446544783774170 207951001623142086 39238862166495986 331368162299019661))))) (.seq (.seq (.seq (.w4 253265449316588694 323598400222992270 101260822604222946 311663599675965454) (.seq (.w4 260020440545567946 77202855534471510 130263813595505867 390060290646020034) (.w4 207670582970101162 260017382526623618 205268635549767446 252981964197928530))) (.seq (.w4 301960568660367246 377107609729433998 207384418037736650 212172877159144474) (.seq (.w4 249606596654079578 116044405205307834 170644782341232330 41741336715828774) (.w4 141517379442251538 100566206399318958 74523598974550522 284649754341216106)))) (.seq (.seq (.w4 207384714309864974 160800197834775574 158548715826383470 98590151952373526) (.seq (.w4 207525902956430450 82769547468326 207800175294089230 105206274213090918) (.w4 100566206399320546 255089796534436346 88457748757022790 126602057596736030))) (.seq (.seq (.w4 283803474147739794 164876834648693686 207944477567818970 277753905184050402) (.w4 212170115512473354 285458652532513918 288727903043134630 353192849924492458)) (.seq (.w4 208083883515119622 112523060130813118 268183395353038698 17814594725945294) (.w4 260020440547135930 98590151987112278 207525902715520114 252737056479321654)))))))
def a26 : List (Nat × Nat) := [(1129,5152227267635515790720557593821213),(723,321038019536245739834391891310638340492273890886729804),(1005,190087015733011609394961363143537613849856900042555421),(516,196025741218470797972977351209271521681425),(348,29232865213513577968645506975726739461601208041501),(278,5152227267635515763691808507723805),(1799,344181789218260294338053668893),(1458,23203568813541118421637690389442531536314554597405),(1212,1557190587378764253614435451719034318107314135917142450181),(1825,12756505291806836765609455220380884899172942091742086211010564),(1795,29256597981968065497863163458577776164507484940913669651869485244513054375403305849178660143045378055)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 34 then (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef90a120aa413c822103d1fec3dc06e68b2214fa29e453b8a6c14d429644cd892c125421443e687230dde1bb4372867c0c0215a42b0053c0a7414e01ec01f7034a04fc0248018 else 0x287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa) else (if page < 3 then 0x28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a else 0x297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a)) else (if page < 6 then (if page < 5 then 0x29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba else 0x2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa) else (if page < 7 then 0x2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a else 0x2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba else 0x2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa) else (if page < 11 then 0x2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b else 0x2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b)) else (if page < 14 then (if page < 13 then 0x2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb else 0x2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb) else (if page < 15 then 0x2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b else (if page < 16 then 0x2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d else 0x2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a602cc0518093010601cc0318053008600cc01180130005ffcbff17fd else 0x30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e) else (if page < 20 then 0x317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e else 0x31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf)) else (if page < 23 then (if page < 22 then 0x327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff else 0x32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f) else (if page < 24 then 0x337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f else 0x33fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d34166828d049a08340e6818d029a0434066808d009a00 else 0x350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41) else (if page < 28 then 0x35806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81 else 0x36006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac1)) else (if page < 31 then (if page < 30 then 0x36846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b01 else 0x37046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b43) else (if page < 32 then 0x378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b83 else (if page < 33 then 0x380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6 else 0x388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e079c0e381a7030e059c0a38127020e039c06)))))) else (if page < 51 then (if page < 42 then (if page < 38 then (if page < 36 then (if page < 35 then 0x390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47 else 0x39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca9394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88) else (if page < 37 then 0x3a18742ce851d093a10741ce831d053a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca else 0x3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d193a30745ce8b1d153a28744ce891d113a20743ce871d0d)) else (if page < 40 then (if page < 39 then 0x3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e else 0x3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e) else (if page < 41 then 0x3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce else 0x3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e))) else (if page < 46 then (if page < 44 then (if page < 43 then 0x3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e else 0x3da27b40f679ece3d9a7b30f659eca3d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d767ae8f5c9eb73d6c7ad4f5a1eb33d647ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e) else (if page < 45 then 0x3e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809eff3dfc7bf4f7e1efb3df47be4f7c1ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee63dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed2 else 0x3eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e407c7cf8f1f1d3e387c68f8c9f183e2e7c58f8a9f14)) else (if page < 48 then (if page < 47 then 0x3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc71f8c3f167e28fc49f883f0e7e18fc21f833f047e00fbf9f7e3ef87decfbc9f783eee7dd8fba9f733ee47dc4fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f56 else 0x3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e) else (if page < 49 then 0x403e807900ea01c4036806900ca018402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde else (if page < 50 then 0x40c0817d02f205d40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020 else 0x4148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03ca07840ee81d503a207240e281c1037a06d40d881ad035206940d0819d033206540c8818d0312061))))) else (if page < 60 then (if page < 55 then (if page < 53 then (if page < 52 then 0x41d0839d07320e541c8838d07120e141c0837906ea0dc41b6836906ca0d841ae835906aa0d441a68341067a0ce419a8331065a0ca4190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a5 else 0x425e84b5096212b4250849d09321254248848d0912121423e847908da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0e9) else (if page < 54 then 0x42ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685850b0215f42bc85750ae215b42b485650ac215742ac85550a9a15242a285410a7a14d4298852d0a4a146428a850d0a12140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130 else 0x437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a1894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd2178)) else (if page < 57 then (if page < 56 then 0x43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487010dfa1be437a86f10dda1ba else 0x448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d1112221443a886d10d22194430885d10b22154428884d109221144208839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc) else (if page < 58 then 0x45088a0d1412281450089fd13f227d44f889ed13d227944f089d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844cc8991131a26244c2898112fa25e44ba897112da25a44b2896112ba25644aa894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241 else (if page < 59 then 0x458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba29645288a4d149229145208a3d147228d45188a2d145228945108a1d1432285 else 0x46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28bdd17b22f445e48bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6)))) else (if page < 64 then (if page < 62 then (if page < 61 then 0x469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519ba336466a8cd1199a33246608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7918ea31c46368c6518c2317462c8c55189a31246228c41187a30e461a8c31185a30a else 0x47368e691cca398472e8e591caa39447268e491c8238f471c8e351c6238a47108e1d1c2a38447068e091c0a37f46fc8df51be237b46f48de51bc237746ec8dd51b9a37246e28dc11b7a36c46d48da51b4236746cc8d951b2236346c48d851afa35e46ba8d6d1ad235946b08d551aa235346a48d451a8234f) else (if page < 63 then 0x47de8fb91f5a3ea47d08f9d1f323e547c68f891f0a3e047be8f791eea3dc47b48f591eaa3d447a68f491e823cf479c8f311e4a3c7478c8f151e223c347848f051e023bf477a8ef11dda3ba476e8ed51da23b347648ec51d823af475c8eb51d623ab47528e9d1d2a3a447468e891d0a3a0473e8e791cea39c else 0x48989121223a44648869109220a440487e90ed21d2439486c90d1219a432485c90b5215a42a4852909d21324254848908d210a420483e907920da41a4832906120b241448269049208a40f481c903520624094810901d202a4044806900520023ff47fa8ff11fda3fa47f28fdd1fb23f547e88fc91f8a3f0)) else (if page < 66 then (if page < 65 then 0x53aca3b15d7aa8761b8a03d772af125b4ebe793902e725532a2b935d2a115c3294916cca9a05c8cc1355012f2151709f15813a7de5354c44176da762503ac3b16862cef4f32a6e53f62cbc5e10c04143d2ef36206aa6952faa5b5fee96753e9a9e1629cc35167f31275c009155229a45248a29141227a44d else 0x4b569a3532b2db657b0bcf931925874bd0b6f5285a8375e9a9ac568d2d5e4ad8a2e9440a8d24eba9a6d6692cb45b52b3313c827985d2c98a15e2aee15036b041869a8d9520aa405483aff94a229e7d798a5105b6aaf413182cd9524ca3817542a7753a29fe12faa84d57a8c2dd784a63f4f4095492da27b1) else (if page < 67 then 0x5cd4b729796a6084f28b5758362dde4f3cb77d7a12f9b57d499b97f42c654984b83927927365b889bb9552a4fe51bab86d647a5615c84b925325a4e1574eb2656bfb00159c4a7e97d8a56957529b916f22c7d49f494052ed2bf95098b445338a8965c7ac08939526de5d38c1dd7b9addb61aa9b855f6a6ad else (if page < 68 then 0x4ba2985d35fa8a84f1ca491624afff58c498ad7a3ad954a7298d563626025b38b0013f4aef45ad6a15541cac08552aa7495d6add3590ea4f1778a9605e6ebd613612a195d92aeed373ac2a629ab1cd62726d35e02b3252e2ae6c5e48b1d9715abfd57509fdd2de2e744c0eaf2586c305f4af299d16feae83 else 0x2bbe57b8a5dd536abc2)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9403 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-9403)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 5, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4357) : wantedMask i=outRhs i := by
  by_cases he0_34 : i<2176
  · by_cases he0_17 : i<1088
    · by_cases he0_8 : i<512
      · by_cases he0_4 : i<256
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
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases he4_6 : i<384
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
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
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
        · by_cases he12_14 : i<896
          · by_cases he12_13 : i<832
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · by_cases he15_16 : i<1024
              · have h := outPg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
    · by_cases he17_25 : i<1600
      · by_cases he17_21 : i<1344
        · by_cases he17_19 : i<1216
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
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_29 : i<1856
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
  · by_cases he34_51 : i<3264
    · by_cases he34_42 : i<2688
      · by_cases he34_38 : i<2432
        · by_cases he34_36 : i<2304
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
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
      · by_cases he42_46 : i<2944
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases he44_45 : i<2880
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := outPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · by_cases he49_50 : i<3200
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
    · by_cases he51_60 : i<3840
      · by_cases he51_55 : i<3520
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases he53_54 : i<3456
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
          · by_cases he57_58 : i<3712
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · by_cases he58_59 : i<3776
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
      · by_cases he60_64 : i<4096
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
        · by_cases he64_66 : i<4224
          · by_cases he64_65 : i<4160
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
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
