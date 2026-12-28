import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3680d8035c0d603540d403480d103380c603140bf02e40b802c80b102c00af02b80ab029c0a5028409a0254094024c0920244090023408a0224088020007a0188061017c05e017405c0150049011c0460114044010804100fc03e00f403b00bc02e00b002b006c01a00640180058014 else 0x6601970658194064c192064418e063418b060417d05c016f05b816c05ac164058c161057814c0514144050814104fc13d04ec13a04e413704d413404c413004bc12e04b412c049c124048c122048011d0460111043410b04281090420104040410003cc0f103a00e703980e403740db) else (if page < 3 then 0x9c026f09b826a09a42680990263098825e096c241090023908e023508c822f08b8227086c218084420a080c20108001fe07f41fa07e01f707d01f107bc1ee07b41ec07ac1ea079c1e5078c1e207801cf072c1ca07241c8071c1c6070c1c006fc1be06f41b606b41a906941a30668199 else (if page < 4 then 0xc503130c183050c0c3020c043000bf82fd0bf02fb0be82f90bdc2f50bd02f30bc82f10bc02ef0bb02ea0ba42e70b982e50b782d10b342cc0b2c2ca0b242c80b1c2c60b142c40afc2bd0ae02b60ad02b20ac42b00abc2ae0ab42a60a942a40a8c2a10a8029f0a7829d0a602960a54278 else 0xfdc3f60fd43f00f603d20f3c3cd0f303ca0f243c80f1c3c60f0c3c20f043c00ee43b80edc3b60ed03b30eb43ac0ea839e0e743990e583940e243880e1c3860de43780ddc3760dd43730dc436c0dac36a0da43670d983650d883610d8035e0d443500d3834d0cf43340cc03240c58315))) else (if page < 7 then (if page < 6 then 0x12f04bb12d84b512c84b112bc4ae12a04a7129849b126049612504931238488120c47e11f047b11e847911e047511d047311c8451114044e113444b11244481110443110843c10ec43a10e443810dc43510d043310bc42c10ac420107841b105c416103440c102c40a10244080fe43f8 else 0x15e457815dc57615a85671594564154054d1530546150053f14f853d14f053b14e853914e053714a8529148c522148451f147851d14705191460516144c50f143450c142c50a14245071418505141050313b84ed13b04eb13a84e8139c4e613904e213804d813544cb13044bf12f84bd) else (if page < 8 then 0x188861f1868619185c6161854610183460b182460118005ff17f85fd17f05fb17e85f917e05f617d05f317c85ed17a45e417585d517445d017205c4170c5c217005bb16d85b516d05b316c85b116c05af16b45aa16a45a0166859516505931644590163c58d163058b160c57f15f457c else (if page < 9 then 0x1b4c6cc1b186c01afc6bd1af06ba1ae46b81adc6b61ad46b41acc6b21ac46ab1a5468f1a246831a0467c19a0665198c661197c65d196c65a19606571958654194c6521944650193c64c192c64a19246481914643190864018f863818cc63218c463018bc62e18b0628189c6261894624 else 0x1e187851e0877e1de47781dd87741d947601d7c7561d547431cf87381ca87291c987231c887201c7871c1c687191c5c7161c547141c4c7121c447101c3c70c1c2c70a1c247081c187051c087011bfc6fe1bd06f01bbc6ee1bb46ec1bac6e91ba06e71b986e51b906e31b7c6d91b606d6)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x23348cc232c8c022d88ad22ac8aa22a48a8226489622508932240862218485f211c846211483820d883520d082b1ff47fc1fec7fa1fe47f81fdc7f61fd07e61f747dc1f6c7da1f647d21f447d01f387cd1f187c51f107c31ef47bb1ee87b91edc7b51ed07b21ea87971e4c7911e2c787 else 0x267c99d267099b2668998265c9962654994264c98f2634989260898125f497c25ec97a25e496e25b496a25a49672598965256c956253c94d24e092e24b492b24a891e247091b2468919246091724589152450913244890b24188fa23dc8ed23b08ea23a48e4238c8e123748da23508d3) else (if page < 13 then 0x297ca5e2970a5b2968a592960a512934a4b2924a452908a4028fca3c28e8a3928dca3128c0a2f28b8a2c28a0a272890a222884a10283ca0e2834a0c2828a0627ec9fa27e09ed27b09eb27a09e727909e327809dd27709d927609d727589d527509d2273c9b926d49b026ac9aa26949a0 else (if page < 14 then 0x3390cde3364cd43300cab328cb302c88b212c80b1d2c70b1a2c38b092c0cafd2bd8af12b30ac32aeca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a04a8029fca7e29f4a7b29e8a7929e0a7729d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a60 else 0x3cd4f343cccf303cbcf2e3cb4f233c78f193c50efa3be4ef83bd0ef33bc4ee73b68ed53aa8ea83a98ea23a78e8e39b0e583908e2b3844df53734dcc372cdc83714dbb36d8db136acda63684d923598d653590d633580d5f3574d523534d473508d3d34e0d29344ccf633d4cf133c0cee))) else (if page < 17 then (if page < 16 then 0x42e10b442cd0b042b50ac42a90a942990a542850a0417d05e4175058415d056413d04e413504a41250484115043410903e40f503c40ed03840dd0363fdcff63fd4ff43fc4ff03fb8fd03f3cfcb3f28fc83ef8fa53e90fa33e7cf9e3e70f903e30f703dbcf6e3dacf6a3da0f5b3d44f36 else 0x45ed17945d517045b916c45ad1624585160457d15e4571158454d152454114e4535149451d143450513f44dd13344c913144bd12d44a912644911234479119445d116445110e443510a442110644050fe43f50f743cd0f243c10ee43a50e643910e2433d0cd43190c5430d0c142f50ba) else (if page < 18 then 0x48011ff47f91fd47f11f647c91f047b91ed47b11eb47a11e347891e1477d1de47751db47611d5474d1d147411cf47391cb47251c747151c347091bb46e51b846dd1b546cd1af46b11ab46a91a746991a5468d1a0467519b46651974659190463518c462d1894621185460117f45f517c else (if page < 19 then 0x4a8d2a24a8529c4a6d2994a5d2954a4d28d4a2d2894a1d2854a0d27a49e527849d927449c926a49a52684999265499126249612574955253494524f4919244490d242490524048ed23a48e523848dd225488d221487d21d485921548512134849211484120f483520848152034809201 else 0x4cb932d4cad3294c9d3254c893214c8131f4c7931d4c693184c593144c4930d4c293084c193054bfd2fd4bf12fb4be92f94bd12ef4bb12ea4ba52e84b992e54b8d2dd4b612d74b592d54b4d2d24b2d2c84b1d2c54b0d2c24b052bf4ae52b74ad92b54ad12b24ac52b04abd2a74a952a4))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x4fdd3f64fd53f44fbd3ee4fb13eb4fa53e84f9d3e64f953e44f8d3e14f813b54ec53ab4e9139c4e5d3944e4d38d4e293884dfd37d4ded3734dc536f4d9d3664d953634d713594d613564d553544d4d3524d3934a4d213474d193454d113424cfd33d4ced33a4ce53374cd93354cd1330 else 0x522148752194855211483520547451c947051bd46e51b14685191460517d45c5165458515d456514d4515141443510543e50f543c50ed43a50e543850dd43350c543050b942d50ad429509d4255091420507541c506d4195059415504d40e5029408501d4065015404500d3fb4fe93f9) else (if page < 23 then 0x54ad52954915215475514543d50e54194fd53ed4fa53e14f253c14ed53a54e8539d4e553914e353894e153814df53794d353494d153414cf53394cd53314cb53214c753194c553114c052fd4bd52ed4ba52e54b852d54af52b94ad52a54a8529d4a6528949d527149b525d495524948c else (if page < 24 then 0x5aad6995a2d67c59ed67a59d967559cd67259c56685985660597d65c5951650592d6495921646591163458cd63158c162d58ad625588d618585d60f583960557f55f657b55ec57a95e9579d5de56e55af56b55a4567558755ed57255c1563556d554553154a551954554e553554d1530 else 0x60318035ffd7fe5fe97f85fdd7f25fbd7ea5fa57e65f957e25f857de5f757d15f3d7c25edd7b15e9979f5e1d7825ddd7695da175c5d497515d2d7475cf57285c957235c8971f5c7971b5c557005bc56ef5bb56eb5b896e15b816df5b716d65b4d6ce5b356cb5b256c45b056b45ac96b0))) else (if page < 27 then (if page < 26 then 0x652994464f993c64999176455914643d90d64058f563998e363898e063758da635d8d4631d8c4630d8bd62e18b662d18b262bd8ae62b58aa62a58a762958a46271898622188361ed87861d987261a5866616d85a6161854614984f6139846611583060ad828609981f6071813603980d else 0x6a8da9c6a61a896a0da8069fda7e69e9a7669d5a736981a5a6955a4e691da3a68bda2b68a9a276889a19685da0c6819a0368019fe67819dc67559ce67359cb671d9c666fd9bc66b59ab66a99a76699992661d9866615984660d98265f597c65ed9706595963657d95e657595a653d94b) else (if page < 28 then 0x6fbdbe66f85bde6f59bd46f4dbd06f39bbf6eedbb96ed1bb36ec9bb06eb1ba46e8dba16e81b9f6e79b986e41b876e15b816dfdb7b6dcdb716dc1b6f6d91b3d6ce9b2a6c45b0c6c25b076c19b056c09b016bedaf76b6dad76b4dad26b09abd6af1aba6addab36ac5aae6aa5aa86a99aa4 else (if page < 29 then 0x7739dcc771ddc57711dc376f9dbd76e9db576c5da5767dd927645d907639d8d7605d7f75f9d7d75b5d6c75a5d667579d5a755dd47746dd0173f5cfb738dcca7325cc6730dcc072f5cbb72e1cb772c5cad72a1c7571bdc6b719dc657139c3a70c9c297051c077011bfe6ff5bf86fd9bf5 else 0x7c29f087c1df017c01efb7bd9ef17bb1eeb7ba5ee47b8dee27b85ee07b7dedd7b71edb7b5dec37ae1eb67ab5eaa7aa1ea27a05e7c79e9e7479c1e6b79a9e697985e5f7979e5a795de557945e3c78ede3278c5e2d78a9e277861e157841e0477eddf177c1def77b5deb77a9de87785dd8)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x813204b80f203a80de03680d603480ce03180be02a80a601b801dff77fc1fed7fb1fe47f65fd77f59fd57f45fcf7f39fcd7f31fcb7f19fc07ef1fb17eb9fac7eadfa97e95f997e5df947e4df857dfdf767db9f6a7d9df477cf5f347cb9f2c7c99f257c89f1e7c71f187c5df157c51f12 else 0x852e13e84f613a84d613484ce13184c212f84ba12a84a6124848e11e846a118845e116841e10583f60ea83920db835e0cc832e0c482fe0bd82ee0a782920a1827e09b826a093824a08f822e089822208181f607781da07381b206b81a6068819e0668196064818a061817a053814204e) else (if page < 33 then 0x897625a895e24f892224688d222c887a2198862211884220f883a20b87ea1f087ba1ed87b21ea87a61e5878a1e187821de876a1d787521d2873e1ce87261c887061b986de1b286be1ac868e19b866a1998662197865a193864618c862218085f617a85d217385c616e85961638566154 else (if page < 34 then 0x8d763598d5a3528d4234d8d1e3458cfe33b8cde3328cc63308c923238c723168c563118c363048c0a3018bfa2fc8bca2ec8b9a2e58b822dd8b6a2d88b4a2cd8b322bc8ade2b18abe2ab8a9e29e8a7629c8a4e28e8a2e2898a1e2848a0627f89fa27b89e627889da27589d2265898e260 else 0x937e4d592da4b2923e48d922a48891f247991ce47291c646c911243b90d6433908e420907a418903a3fa8fe63f88fda3f58fd23f38fca3f18fc23ee8fb23eb8f9a3de8f623c98ede3b48e223878e1a3858e0e37e8df237b8de63788dda3758dce3728dc236e8db236b8daa3668d96361))) else (if page < 37 then (if page < 36 then 0x985a611982e60097fa5fd97f25f797c65f097965e397825dd974e5d2972a5c296f65bb96d65a7968659d966a598965e5969652590963a58d95fa57a95e657895da57595d2570952253f94ea53794da53594d253394ca53094b65289496511943650993ea4f893da4ea93a64e293864e0 else 0x9e2e77e9dde7769d9a7649d8a7619d4a73b9cc672f9cba7299c9a7239c767089c1a6f69bce6e09b7a6dc9b6e6d99b566ca9ab66a99aa26a69a6e6999a4a68f9a2268799da67399c666c998a65d996a657995a654993e64e992a648990a63e98f663598be62a98a6627989a624988e61c) else (if page < 38 then 0xa04e811a04280ea03680ba026806a012803a00a801a0027ff9fee7fa9fe27f79fda7f59fce7f29fc67ef9fba7ed9faa7e89f9e7e69f967e49f827d99f4a7d09f1e7c69f167c49f0e7c19f027be9ef67ba9ee67b89ede7b59eba7ad9eae7a99e9e7a69e9279f9e7679c9e6a7999e56794 else (if page < 39 then 0xa7469cca71e9c5a6f29bba6e69a6a68299ea67699ba666992a64298fa63a915a43a8f9a3da8f2a3c68f0a3be8eba39a8e4a38a8cfa3268bfa2fa8b4a2c28aca2aa8a9a29a8a5a29289ea23e888a1ea877a172859a162846a112843a10a83ca0ba826a096821a08281fa07a81da07281a else 0x2ae6ab66a91a9faa7da9eea7aa9e6a78a9d2a71a9b6a61a97aa34a84ea0fa83aa0ca82aa09a822a06a816a04a80ea01a7fa9f9a7e29f4a7ce9f2a79a9dfa77a9dda75e9d2))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2535 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 39, refAt (2496+i.val)<10983 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2535) : refAt i<10983 := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := inPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := inPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := inPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := inPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases he18_19 : i<1216
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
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
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := inPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5929, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2535) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5929, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200340233436211097 128854827952940955 142360309863752450 107740996336159942) (.w4 354879410272011966 202039498610118022 12285796070786018 198519305033023774)) (.seq (.w4 211320888688842694 356421763061321670 119419394582449986 262690647540171726) (.w4 121811949151659930 354880449928829082 4855536022130050 22599011957539810))) (.seq (.seq (.w4 356136633071763550 272260795468588906 60734593808927734 327569495816867798) (.w4 3029539238650966 116752391667253386 356277053034403994 355021182820352390)) (.seq (.w4 356562140077949570 352900886562635863 327572240250768742 49755055339676838) (.w4 3031922826352170 354880449929745982 355017076823362806 356136633045549950)))) (.seq (.seq (.seq (.w4 4298225227835279 70375191150950 199637645833740410 31455518098396722) (.w4 34245233478926430 132790087367990038 317295332759113610 139547226454428866)) (.seq (.w4 12318204616316510 13019285240485822 633320851309690 140104841840099338) (.w4 355439057458374446 116468692072469722 31465658518932778 199079243932696670))) (.seq (.seq (.w4 22598101662370950 337849266987706222 12174177142505518 4855574530561570) (.w4 3310893982613506 34270499717425011 7254665024212298 12037326930385686)) (.seq (.w4 6966546508357414 633320975040882 22026071945975334 205133116547600222) (.seq (.w4 8238891890839094 355156783829423342 22591929853480678 13722006075680618) (.w4 112807172333184906 319027574770310238 119135093595770757 139966608397472987)))))) (.seq (.seq (.seq (.seq (.w4 187815224365747618 87335507894275886 188559279987559754 119420030311406261) (.w4 34270641749953954 109146188455710026 132794335146869498 201471712684348654)) (.seq (.w4 279579116045667702 70516953121786 318987330636555006 98172195885098042) (.w4 78745543266995066 61013143718659802 60870817048102606 327714575347943114))) (.seq (.seq (.w4 142645856441670566 116752576536192014 355584098591113858 356136633045549950) (.w4 335000142407608206 119141398636856066 319125864975339415 194713993979170178)) (.seq (.w4 104081976446487530 355436274311565210 326304151013622750 98172195885095410) (.w4 95634462770793138 61013143676849142 60730062380926646 60026405003003586)))) (.seq (.seq (.seq (.w4 140254740705647278 38919711721463450 914941883256154 80176564869950) (.w4 318985617228500858 121819126043054034 355017076823362806 13722006075680634)) (.seq (.w4 323459668561569674 102248768369531350 60448587443276794 112945268336166598) (.w4 58339415070772363 246786907550713418 104078407138352934 355436274330698582))) (.seq (.seq (.w4 92960763960296414 189085039830699574 243969211560788943 120268660027491278) (.w4 25122567269848410 57359788928999434 6404034629010882 496285869613322)) (.seq (.w4 120683738442039302 198941715034738558 4855595824518674 224696087023920926) (.seq (.w4 187116205398496514 13732778121434302 355584132773773406 221591864866449254) (.w4 112663478979635050 115482885328144414 126175425487899374 76632354855256794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136699062807105078 137719997115080522 226105136763968586 117590077858192138) (.w4 138418921301675322 324190941258226443 112943670685534778 94790068000857914)) (.seq (.w4 140108436815154062 290279623287574410 119416774652396362 118295728262289694) (.w4 277754077081964382 25121970276205022 15692884956480662 70375186956558))) (.seq (.seq (.w4 224687548340306066 198933129463008554 199639797284935194 38495961710925350) (.w4 314620409745801487 51159156420744458 314625512142471318 190494282903388802)) (.seq (.w4 66787786212480318 139826867333433214 26670572259053058 257237202872896826) (.w4 75653437523299841 132788485525407406 128003084333423758 41165958262495518)))) (.seq (.seq (.seq (.w4 774071224303922 5559291851374598 187398822664929422 137715220914312390) (.w4 41205158283119402 96341603379911301 60452981118274038 60313386091611854)) (.seq (.w4 322219031492888266 324756107585979386 114913415652775178 138419595565665066) (.w4 30611367966344082 118574969638030662 198798464748955494 199639797284935194))) (.seq (.seq (.w4 355018318083723134 288265851686032678 327428105387581090 35827661853097986) (.w4 142502490266082970 198798464836635946 199354761962395158 41208903423430526)) (.seq (.w4 195275582330184821 117596142482163790 326309918243785514 60448587438295894) (.seq (.w4 326696918295316582 67493648042236646 271560218771523722 70383782527202) (.w4 187398822664929430 137714537939408070 117592934055611690 120260293506700818)))))) (.seq (.seq (.seq (.seq (.w4 262265484353669930 241300357574984851 87328498562570310 132786866184719426) (.w4 118295728146681738 34843375515406174 16826773738821318 57351293184705518)) (.seq (.w4 492591966651842 5277812579696646 314625512138145934 119700852394492786) (.w4 355580026776790886 199639797284933350 262265484353672742 83071560031610730))) (.seq (.seq (.w4 266352369044360322 29065467667484462 34273849889725734 58339298875739998) (.w4 16826773738817142 25122567280460782 51863514988093446 774071218668130)) (.seq (.w4 5277812579696646 224687548340306078 118572298210190062 22592084505726282) (.seq (.w4 199639797284933350 190489365292455462 114913414776853822 221591465656258446) (.w4 38495961650243450 355051312317275422 327154460196545605 92964938858437678))))) (.seq (.seq (.seq (.w4 100560524080777862 108024150732088575 262552607178032846 121809354935701382) (.w4 223600943321124170 322222652208258897 73114965887097278 253683525588027062)) (.seq (.w4 48490530920929886 27797142430354814 283234854592774858 333200227810083326) (.w4 14576352470175234 191343449583714710 121812310024195450 199360744778438162))) (.seq (.seq (.w4 100560523983787566 253961487189871810 134201198854213502 120123129281615142) (.w4 39905544058510566 211125585772818 17952673407107698 118574922496544134)) (.seq (.w4 30610526137156226 326687190236601394 95210970503125734 292951655587319146) (.seq (.w4 100560523997550706 121112359025053082 48635370041836514 204149878114002547) (.w4 208089144805496438 262551791135426862 33989896794869638 10569146639986))))))))
def a0 : List (Nat × Nat) := [(2523,3204895567269431101057312231661579),(2524,14433867542576144405882628454927965835816421392395),(2525,96718677547956825762431008),(1334,5620122668424927160434789843550138546889629749),(1982,3114270413758333963893354354815803408601113078770784665632),(802,692857439255835711437260865365239685316770),(2526,72845381401944254518231057),(2235,18278913390999857266596702123861327876),(1485,104913069475680680099954817508420769727017144601513854423908040800),(2333,8417831408084383200636677796397152),(2522,1477500820898139263366915873777686394552916844277590654993),(1588,667034812235194548351202332684400490257659344633450494960769478147541312020545541),(273,1563325809208497233391043204029460657636968926685975379985),(68,859447452965039035848715612156592782521705637455632456367143739596810),(2460,1771268650521710470438208190814749748095379539838977106038037038624686492949284417255635801374935339281017239101979313528995664731112768336015711187452234530821)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292667290019898993 46514936235101526 70877730374750 220888366303486206) (.w4 116745416753745562 22591985498000170 4011454466952934 253961731906145794)) (.seq (.w4 9681481377058162 95775294890124089 104083406470317750 63550549338721474) (.w4 121393623827159954 121676163932163962 131525923995582738 22591873836060038))) (.seq (.seq (.w4 14288761585995658 134196787999743026 316976303539292970 322219680165724162) (.w4 121673651319283606 22592037044031130 142496829479132210 204142666971783063)) (.seq (.w4 241579478809380534 17803337679963826 275644341934302150 316874120972275670) (.w4 1618646509487194 21603876625121298 220891836893046534 116745416753745562)))) (.seq (.seq (.seq (.w4 114915228110490894 4014611179310378 121112359026753654 4157530498957431) (.w4 328413959370473747 326731912766363210 117592912528220118 94790205341764978)) (.seq (.w4 204143194238847570 114215363311770098 286754477283019442 114915228110490894) (.w4 264067464660847238 322220418841778986 286758802342223102 100560631358756998))) (.seq (.seq (.w4 264067464660847238 63550443000239478 220890690115019718 104958050807909646) (.w4 220897510461348961 101514716465139058 121814242646237930 112662589833448818)) (.seq (.w4 327150951270779738 74950540306619646 220894860585147490 114915228109049102) (.seq (.w4 255687724694571942 120692418809766993 260720468550690506 255514843789725654) (.w4 95775294835205062 225815144850589362 199080979276827554 131525923916946718)))))) (.seq (.seq (.seq (.seq (.w4 100560631485762830 128002861018844354 209068569245158311 192464637988771442) (.w4 94795449528159142 121108197297428614 286791723275848490 39905338126173273)) (.seq (.w4 20336569215418978 9641040040886834 286756856652824694 121811888924983410) (.w4 22591985499704666 139787633902033970 327717075186820198 142501060211573506))) (.seq (.seq (.w4 284931392476748870 220893563316803114 116747826239442250 284959099306836610) (.w4 19915452216451781 39476867631358666 28508036589749342 30611093171539238)) (.seq (.w4 284961925552348210 259874892646778909 132751833226090554 22588489615608242) (.seq (.w4 137715422691140322 193166426924322574 249742321749919490 242427219500927834) (.w4 39205374359705250 263251583003070346 114918239004855862 117592268412882262))))) (.seq (.seq (.seq (.w4 120263879924845354 14295602395191430 87330280970325450 262129578672852270) (.w4 28643225044328410 137713477100964770 102536857497571166 95352541109881690)) (.seq (.w4 194717713422028102 120263901299545718 131522689821645874 262270406442161694) (.w4 104082572303502606 113792248891771526 202739484030602398 96197215163059366))) (.seq (.seq (.w4 327150225379100334 328418963039266030 122656417033033862 262270389198851266) (.w4 104082572322900778 113792248891771526 202739484030602398 96197215163059366)) (.seq (.w4 327150225491166894 114915902511850734 355019356666039082 124204739767378350) (.seq (.w4 263253064780548226 118434292455906354 352169639357126190 76635614830330670) (.w4 216950461185985810 60307849915079682 196830635567031294 253964515237107466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199782957238521202 194716489248742686 119560166529901806 95213113586683662) (.w4 296889521009169950 241438754085473582 327710439371382074 199079248321908090)) (.seq (.w4 332638996059330094 87366466131660442 95218168962027277 332639227857538438) (.w4 87331281759571610 22589541837349295 298436737005588238 124204740028862302))) (.seq (.seq (.w4 263253064780548226 121112359111692246 199079244030217630 332639227852823838) (.w4 87331281759571610 325458347561098555 326729666492043102 216949950085007490)) (.seq (.w4 75930926648466434 60167121058204510 324190645044971198 196829411501349798) (.w4 203723735735801610 332639227924649622 121815037232220970 114915902418914650)))) (.seq (.seq (.seq (.w4 218040220120977050 87471761560901594 194717417061288310 216391247872068586) (.w4 121816557638067002 83248064811961638 107737671983238278 255516510110288122)) (.seq (.w4 262125403921386142 322220345809898362 355577053816789126 216673354191146766) (.w4 196545844765070810 120263901299545730 60026374992367006 103379285198179506))) (.seq (.seq (.w4 96341942629369550 131529016251844278 82686531147109918 82722176265165510) (.w4 270710781599882137 82689461388515798 98172397808329874 107737599006542514)) (.seq (.w4 61293020924021598 61152279140566718 120266925050895270 131522689821645874) (.seq (.w4 124168250859263518 105063204505724794 120263901325102038 196827379792025118) (.w4 273382573287577047 248616142710448562 117730596306488886 216530812936329686)))))) (.seq (.seq (.seq (.seq (.w4 95774908194687842 107877129568847558 129977072813149166 121110688492490074) (.w4 189229556951354562 226802055510788887 216666576745860398 60730062324304734)) (.seq (.w4 288022214208849022 194995473233024642 121811343544486322 114915855247019354) (.w4 189227267772847634 194436844019847126 4020060491060698 118714715191316238))) (.seq (.seq (.w4 60165291506074730 202741141716010110 121810961380347238 114915855247019354) (.w4 189227426647578130 195034978345357270 214272828451131229 226800358794134622)) (.seq (.w4 135604163101658570 233700786558277630 96197550162388010 60167138217626334) (.seq (.w4 107597089155647158 99859198786344406 220896243445601754 199221665147456902) (.w4 118434103406038386 142643219210901038 301362903549679130 71328680975594))))) (.seq (.seq (.seq (.w4 235243912355581494 121812086691404958 199217928526699570 84767019912599078) (.w4 135609333985380766 87331578166847354 201472322569573806 95774491582860130)) (.seq (.w4 60449665439958726 107597110630091770 196123915768367406 192467270805165746) (.w4 121110688492490074 286936558166281410 196264610340735349 85184301696487066))) (.seq (.seq (.w4 199217928637719650 264377581755337079 81285161622241582 84798561140410634) (.w4 105063178840509406 199780534883389198 106931386425218306 70749091340661)) (.seq (.w4 226805641559084598 106900973670043082 195138487075015954 129977072906212790) (.seq (.w4 121112359110249862 262270397776596162 85643110505453134 322783274331605850) (.w4 323768445305817122 106932047808501370 0 0))))))))
def a1 : List (Nat × Nat) := [(1855,348489191548184632967406406598062087864477),(745,1563325809847926500468512329405425407773925896318544617500),(28,2843673082403041723458560143266933693760151569),(2024,2854801673441519258492826421120763593163538449),(278,5192853995935480510330130039668764),(2363,23295369891048044231640238655048461653901833396358),(587,149916247450674826002956461),(1397,45309405599771464281988491904471380310054299861057),(2038,347128061999371235862689509645974481018956),(683,347128061938524007051734498374132660052044),(605,347128061816782507103721026003667060924492),(759,12806765041010823235592511713883222806389315835871314536136776)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 96200152939563997 4012193368148959 118714740876185034 196828956136508330) (.w4 324195137655735982 107597071968968502 220897338537479002 131522689820855686)) (.seq (.w4 198938506541864478 202453812853544494 106927907513373954 253960920164800609) (.w4 116741907826414790 121814375734778158 114070342434655602 95352291991821314))) (.seq (.seq (.w4 121808418704395178 200906271653563738 40462043027805766 142502481655701498) (.w4 79453820931905042 118712782333742782 129977073009363970 5278869352810850)) (.seq (.w4 207526216268185614 220893434468311186 114915855298006406 262270376376995482) (.w4 189227684346268334 86169464008806354 231163912442153626 318281968227125470)))) (.seq (.seq (.seq (.w4 5138127569495930 104787841183711242 118433858591722378 121112359110249862) (.w4 199217881413522966 200627420895581446 60173851482294495 110410413155093638)) (.seq (.w4 138419024337118194 209637763998352198 220887906754437758 192464225605979802) (.w4 281021262996641402 217371041554306645 217410357792020034 135601529971742405))) (.seq (.seq (.w4 62845922208714030 323768436706445142 45396621168288726 226799662928036450) (.w4 79872620154654154 12878715255852390 253964467900192902 198795716055862642)) (.seq (.w4 199782953022461462 187257307904023838 202597792974312706 134196130856470751) (.seq (.w4 287747508124058254 5278869184256302 121814169613697038 262270380599221298) (.w4 79909488077770350 62282280900564609 128008113799241698 283097080653352718)))))) (.seq (.seq (.seq (.seq (.w4 226798881540349842 45669325713507430 103937081231876538 85225304672767354) (.w4 253964467900189990 198795209255491102 286936558242043430 273105234370698733)) (.seq (.w4 322220315752860218 138418689421942586 29344636183318070 310687280637477702) (.w4 187114504428126862 266207172489090250 322220603508589658 110411594081311370))) (.seq (.seq (.w4 29485399441477174 121112359110249794 107420013107809946 204001598663100078) (.w4 287177295555529062 105064042012282246 103379477629078146 60730096783920022)) (.seq (.w4 308858251755325130 118712752306326442 260861158831759986 288028051092213114) (.seq (.w4 27656138422288950 39337332733706246 134202470244358446 189227332046626778) (.w4 121112359110249862 198938506554051778 199217881413522986 121815801726142687))))) (.seq (.seq (.seq (.w4 279828817957297434 314763616918375490 116750167083392930 211258740644142) (.w4 99575679311486642 121249484531632150 196543108862646742 121815655697946630)) (.seq (.w4 114915855298006362 262270406442161690 220893567622389018 241192463498811890) (.w4 17240593581415861 239046762291727682 220890857681263906 60168194940145306))) (.seq (.seq (.w4 189475852852725418 70972220448438 262409271421502250 120404887764672154) (.w4 334891002005621546 241159692921805642 233704557602475282 95634278080645862)) (.seq (.w4 102389574449958066 61293020924021894 60307871390172846 240313356673943242) (.seq (.w4 220890088876481446 114915855298006362 199360727672098458 277009163376072238) (.w4 28508891521287778 312970768793928550 124204739773670013 253964390549096578))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105064672454086002 128000760934760562 349389604520002686 121112359110249830) (.w4 100560442446910994 104891973882552354 128004969824066602 253964467814073130)) (.seq (.w4 100560523987850782 138424869783510059 200629035845880470 74915275333897958) (.w4 241585732356999086 312933943656909462 117453180103757662 199640141115493766))) (.seq (.seq (.w4 100560523982083630 120263879843587190 220893567624880162 219844549450799) (.w4 226799662964736002 492918574875030 198940190172184690 241163708839306954)) (.seq (.w4 289433385865907570 199221660859698918 45538046006302239 277014308678992438) (.w4 189230519103193090 199639741632156934 103515752616793638 189086573139266066)))) (.seq (.seq (.seq (.w4 74950256963654899 60730457531816870 102388367555888814 326901121466829654) (.w4 196267191467056985 96336664246426534 60448986849675650 194434808327243794)) (.seq (.w4 287213695420405166 61856224424822681 73396831469635254 75656233564314482) (.w4 67490714565936810 131522788700655434 195138495526276610 256918164104583359))) (.seq (.seq (.w4 247207629587941282 195138495531131974 100559845339994995 252135476428901646) (.w4 79334602770042 28500284330279474 80295090181050206 195417625496455386)) (.seq (.w4 207945705871709610 327151423665149686 100419258313022750 192465256346883874) (.seq (.w4 96337424396786738 308709993757740074 34659672149921550 115197905590624902) (.w4 109145257372618146 139548970084274054 308710114094386207 35115061268417806)))))) (.seq (.seq (.seq (.seq (.w4 253821840537092102 204005060418800670 253961740509058734 97046290558455678) (.w4 23152019191696842 94929985087018754 75648498212997926 103234136822320186)) (.seq (.w4 61011571716327094 73396844365678622 80296623488309686 204145716427820698) (.w4 135609991226527702 134195306253191298 309100596308809130 124203447018915510))) (.seq (.seq (.w4 196262050337857454 309167188647289414 54405293537955721 207240176028686950) (.w4 68754465817559930 109430486110635902 85500646309430982 195134866340648574)) (.seq (.w4 14570180808349106 124210314743847986 198940185763972710 139966681633425791) (.seq (.w4 58478202687655810 139548970178514338 4408701381711274 349101077366117930) (.w4 207239299586788190 140108393886326798 119559406286211722 263955768868804374))))) (.seq (.seq (.seq (.w4 253820066695939686 329967702361837002 73116112454093950 198938506668087430) (.w4 187258605051516362 199077530404328706 139543558440297030 283838293384431534)) (.seq (.w4 94931660189011785 68758881043942014 60449064168262698 195419889121959810) (.w4 309280614437295530 196266177902483590 142643429673735798 135609991285380634))) (.seq (.seq (.w4 196295722989979778 119418617427988361 136734456649556106 250590174021492750) (.w4 140108393869414218 42856328311539130 74950647808460346 351845932407370)) (.seq (.w4 40042063923447690 292672396774409338 120685456521370306 76633673568687522) (.seq (.w4 198795960998497546 189227735887582742 262270384914240774 196297200455066182) (.w4 139965126819254145 272963663756856530 98484061890615778 0))))))))
def a2 : List (Nat × Nat) := [(1544,544517588423350100416787502881695823167500),(2194,1563325810670210746858474892234773635888342286731951333422),(567,42374030983493958386684687306925375493),(1747,675201973269638010944152709190947182051490),(605,45309394430341889313478416966667635803546679083056),(2056,306288029599617717952496428564909438377989),(1415,23295369891045717798604734708902122173577858244613),(1803,19111286260513657692165),(1968,519972726879269873542227642107636994121733),(1340,686050130422987024184719568970072433033221),(2322,2948702526805608291296124331299458356085488641334733488158),(2040,99563974295328332096733859417780438950282223731818807461969256476),(1583,121778034673792382220801950940141003203622838846242915571300761605),(1756,20372054380084687413718410676795887170316261253144),(488,1025091429851118351302052233358),(775,25310782355294979605397050511502761954846404129335621351596080),(2197,318541684397455239115490067424089598042251),(1394,314455138793945385045134562267739315568686),(699,207352658781947569081061710082419576083826996322319867911831355452)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136730737260169965 231873823217491214 329822506715123014 220897596399749202) (.w4 202597788688260146 95632959626221222 201468645952916538 40462042977211846)) (.seq (.w4 40321301205026362 40039817632613062 198795385412591610 96092778728066318) (.w4 263962524640806481 124201119357797230 117729260782035234 253964540847393450))) (.seq (.seq (.w4 187257067450077054 40462042939462862 288020500427638378 117592238274581762) (.w4 351073454026755638 277608967255952658 140111456322258850 253966787134425770)) (.seq (.w4 241722870585429886 241015863007053942 187254911466673470 114357213145665494) (.w4 196123838358161086 327151625464914502 131525365661898886 134200911171193511)))) (.seq (.seq (.seq (.w4 119560119451066906 138417770269968746 139548969985187162 187258605053220530) (.w4 352176618143746 142643219299894394 135609991226267162 65375524851063511)) (.seq (.w4 119426421236368018 62002579596840678 139548970081519770 128010166855339990) (.w4 207801334780561123 124210546652676750 128003775823546082 308710607848676054))) (.seq (.seq (.w4 66643459432845070 241015863024093230 288020504722735254 131526516657558786) (.w4 220897471737566746 262270376380143222 65375524851063491 139548970083353222)) (.seq (.w4 189225905099345142 73717326352818170 102815703891515585 99296244489063154) (.seq (.w4 221316295665683187 102107060199688902 203442256484538515 318454651868190359) (.w4 21885166939217693 352919647879182 246505762272019578 200490020528128650)))))) (.seq (.seq (.seq (.seq (.w4 307689416034948686 299882469957640522 251146063007391053 221873769281421626) (.w4 187256938525172010 221908738868188690 61012104465818765 200482860777932462)) (.seq (.w4 239435784391169374 124205096318994574 22870552696655590 220891110965710526) (.w4 200484248218046106 75648236150920774 234716756751850335 140104403956866597))) (.seq (.seq (.w4 126174802692997878 115200895085120630 99156722534520574 139683458478706570) (.w4 77055765703887558 200484248218045686 187397676078143046 60168392332086398)) (.seq (.w4 100278383416379494 76070474631026138 35255975636567466 40884478775459850) (.w4 211305985802242 323066587722351734 202456750437500598 262270376324175106)))) (.seq (.seq (.seq (.w4 132789786895128178 220891501733680718 207377623503112867 134196032059674462) (.w4 32723547104548590 162486427652260762 158967874477691390 164597292409885066)) (.seq (.w4 165300911164035414 166848971966714142 168819249560490222 170367310394626242) (.w4 172478329771856026 174730090933194866 176841118900490314 99294784291934258))) (.seq (.seq (.w4 260301846878294970 14285299762007606 95775651338984782 166287473702407870) (.w4 121112359253381802 178390038737130686 180219888071939042 183456884674598526)) (.seq (.w4 204567589525984370 145039823803195382 143345523628249102 143628725221789670) (.seq (.w4 75648236162847938 150383952849603362 76070474631026142 16959354830525650) (.w4 9782490244252222 24982134691529922 211305985802242 323066587722351734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 220893361412048566 142502481665791610 246507880819136018 121392206369330978) (.w4 775139712536174 261703139914744794 69456245319241034 60730535071779618)) (.seq (.w4 202453104007906990 202632981651985990 102395372670621753 196260280793236098) (.w4 327851314465934382 191336362832367494 195134866327149618 140105683745838514))) (.seq (.seq (.w4 217938226561878826 120122506780153238 131522887466948742 134168017149170886) (.w4 237221701830648434 128003084337095938 308996699917820531 17385304037202110)) (.seq (.w4 3595066197740834 60735826352737578 258042629546123890 76635125197642802) (.w4 194435490965949806 187256938538274170 70972202614922 140108076235825310)))) (.seq (.seq (.seq (.w4 493249261800234 57772749981025902 220893700948561246 293971267922103074) (.w4 333379525588624641 56929974223708365 49613639102439586 3592424556662670)) (.seq (.w4 76641735222297218 327150225382247670 121392296582384418 121112359110119066) (.w4 31599919204344934 121112359308694986 128003084377593370 194435491013398414))) (.seq (.seq (.w4 220891153821672530 327887177255818906 22599175220562973 109571846424690790) (.w4 60447694073825530 249044844871091902 69174745481414718 217941456278725734)) (.seq (.w4 194434795317036418 100559995898761102 131525924008824174 120123142367153530) (.seq (.w4 97463675575832118 261000706661354314 211954813308810 49751250005721702) (.w4 117307035262591590 97604572827684702 98174356065945278 69182308910958278)))))) (.seq (.seq (.seq (.seq (.w4 128002865431252634 22588476513127766 97144600132131890 214560732823227090) (.w4 97604572875920990 60168194758608574 122802496538773162 120262784496766862)) (.seq (.w4 60731514118152382 22588476707899066 352507620953986 283237895697401106) (.w4 116745760537775446 85255429627123222 114920725647007221 276201033943027598))) (.seq (.seq (.w4 21754677351745910 121254127321284618 102388861496926066 60589342121856098) (.w4 60870825673434170 327713312636344454 60449691265604082 131521294144571058)) (.seq (.w4 30611093062880554 121112359062802270 293657808469132987 120402443955537530) (.seq (.w4 120966940297727886 22589301053130426 121112359108673638 255512249510727518) (.w4 326301698611415710 69455808133532390 60449691371378194 120129447386744498))))) (.seq (.seq (.seq (.w4 322220345809898362 220891501739837358 85781966846594615 327711379892937766) (.w4 74382028491135910 220889599014669878 117448494386318678 296008234618523290)) (.seq (.w4 110973285633691010 231869184713363338 54539627397582666 14570038860120942) (.w4 23020060693438102 283941527216393958 111403791654788314 60448604595096454))) (.seq (.seq (.w4 217934940713191662 135606559649764994 194432536218766606 199077530321620878) (.w4 45669325727408342 303783253741994694 203586760621892866 116744046639126662)) (.seq (.w4 117454889525513558 348965093421848078 119422418341268898 73123194846781318) (.seq (.w4 96337755035600574 187254924312647814 140105692409040854 348965093236250126) (.w4 218217120099667362 73256987498585990 283978781695745074 0))))))))
def a3 : List (Nat × Nat) := [(1712,4685761567287399751676555403264046),(991,4460426743351477553298344282949671736895217711),(523,185826793963599),(700,762269890943520821536284395634692530970720),(1572,49328535083372976080392851653660028241885569056864),(1445,152334099125939478508265592),(2262,11068609456305921695749),(1447,3780150555829669763893301360980702288094019590),(2130,309509191252467057186836717573),(1576,20771357889675267874785598503894786053),(1427,125434983063088533469413511),(1667,111225640025578958186094633),(923,306288029599689523615476991325705360441374),(1751,21103969186671922351597073222745907248),(1439,68626304204944312083278669509636972574),(2368,2375309790213224993444468464064510660617224220),(2201,2509137400605359348673698184621714720027803665),(2012,7849857085281379223018245213913232),(491,306291186597333904868243564357864934440977),(2101,306291186597333904868243469752035988324369),(685,843048738869055744192219220315532043719739742177903816970829088454092136569503791),(2017,68138808408662515175510214348378856012551341121733372261428902485739468343720531672293381)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 49897515117645781 188632085123501966 222861865367569854 198941478601822046) (.w4 49897403365791258 126174759771112322 252135476482381326 109708722725521018)) (.seq (.w4 202738577795385022 120260628418599410 139690957573136086 3589495341777794) (.w4 16677875829383362 21744554029287018 45528588220432390 142646715177567498))) (.seq (.seq (.w4 309837856318629122 199079248323612314 120967567245777970 195419957623720746) (.w4 100282201593947218 279545792401050966 74236366750110 116742436246725986)) (.seq (.w4 142638614938588686 189089227300995162 115344058054710810 41732812198842142) (.w4 288029631787507466 40463297189445770 14566345396256770 293508974979260478)))) (.seq (.seq (.seq (.w4 131523342670040566 80856665836297230 60167894159526902 74382023965214398) (.w4 36527603892553650 249045085263298626 142645856344548610 188950598675143486)) (.seq (.w4 116745330922689790 253966873153705490 100560627067065870 120406885031151710) (.w4 100282201593947218 279441332356746582 275640136972043622 45354140792853758))) (.seq (.seq (.w4 301672290468823042 198942131422953722 2322265230349562 23016654753439386) (.w4 337145433381110430 40041200836354042 4855595819663366 142645856144531210)) (.seq (.w4 188805106657984594 198795265153371474 5101823258859030 2182532732616714) (.seq (.w4 199076740210693386 107418990722749966 105068753688005802 114105562561714514) (.w4 131382446228052297 4999829440112346 3166660387864606 348404064406798342)))))) (.seq (.seq (.seq (.seq (.w4 14285759486829198 58198634554789110 348436899467304302 119557439132739369) (.w4 198660458870767647 121537418278833482 257619978998586626 34974565137586486)) (.seq (.w4 131239054363657810 94227685118250390 69883114686057006 349947409102081686) (.w4 120688312762567926 348395684754163318 349248167047794310 227121197321360910))) (.seq (.seq (.w4 111115887127897425 325316823991651734 228068130091636174 352343231045543622) (.w4 127018596280369542 194151031147144878 198661623021768326 111151462367825582)) (.seq (.w4 251009319944915501 58200867932808946 350827405249813870 284783538245011049) (.w4 350793964485550074 102392568142435778 257621825825999810 130676057239135886)))) (.seq (.seq (.seq (.w4 299138242316412586 226383214422330454 96619268702800986 198798662485481094) (.w4 58194983765480982 3449415049350826 13732623328283038 201610470134064022)) (.seq (.w4 349248167255019146 228595815151766862 199639681317535882 275641301108336374) (.w4 23302811396541762 60167808228468394 351214424508271290 130825277217505670))) (.seq (.seq (.w4 130962385577907738 132224646279800674 132085790311390574 220151565838126438) (.w4 49611534727317090 115479110010605222 121535284514850406 299421516961218566)) (.seq (.w4 28783352643918826 131380290124973562 77486456383932254 116748264284161774) (.seq (.w4 194294843666795194 130821407628924366 201610470196058450 1059407701020298) (.w4 349248167047792246 96655153185492302 99012222737124085 61011545980734174))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76638750250306394 220890436588866338 130960225274500494 99293955446220642) (.w4 96662128301772314 34977094844491637 299144517263624342 84795047664487362)) (.seq (.w4 131803301721479494 253407629584574206 85922201629562806 65937422480771926) (.w4 60167138260355382 96619096898214290 130821407629055330 131665991477827922))) (.seq (.seq (.w4 127026408827721314 265083094493233182 96655501066446534 86630871290939753) (.w4 253398266870173346 192603245185278870 201610470191338878 265089884904298834)) (.seq (.w4 65938045289309894 196407881692022514 98025513977710982 83003522408457302) (.w4 318701092610713209 101825770029777282 350093992086281238 246227230309155654)))) (.seq (.seq (.seq (.w4 202879293653975942 228071252543084170 58205777021963594 119848629542784686) (.w4 102107450897403562 100844404299466414 220897476011427518 312086168676112755)) (.seq (.w4 86768671212637842 338406939413515938 116752194345965490 228071252543088350) (.w4 132224646609178250 85783156642487662 281408436103383994 26818649944297126))) (.seq (.seq (.w4 34692841120793310 203298924814862742 354732835978156370 281443449828482414) (.w4 125470320641777033 349803471947239054 346566776143021018 236379415972618046)) (.seq (.w4 60734743942079382 98025672895564246 1064248103601838 203302043002276538) (.seq (.w4 193871793824929422 130959885972082334 265083094493243234 321099608519675214) (.w4 127026241414432898 341502507241874343 194154548723386046 354070994503669090)))))) (.seq (.seq (.seq (.seq (.w4 341501360273826845 349247037529065302 28499343788123627 49332138365624418) (.w4 132233318132950858 131663611974454050 116752168541296226 354027808517852462)) (.seq (.w4 127019519688509194 354732836192721030 85783156642487662 68758364762508218) (.w4 101827603849741126 102388840232196402 228067438678578822 116748487660217834))) (.seq (.seq (.w4 354732836192716554 128989565567573358 350226947054413315 131382450463251106) (.w4 95352532519685806 98030685123189718 252979189722973886 87048784517860994)) (.seq (.w4 350086437496360238 198938631174950182 354732836054437534 228067438601117038) (.seq (.w4 127019519896266438 255090697662077062 131950167819098178 312656385639255438) (.w4 25121802780214874 51863514929635426 35395480469045262 81561362411619302))))) (.seq (.seq (.seq (.w4 226379817070305086 23574708313982590 131807304415119378 220332842426901406) (.w4 132232669278703002 131665991477827022 354029144328840086 265089884904302058)) (.seq (.w4 102106883964472654 228770649290378174 122374680019404930 235527307112687266) (.w4 194157293095554406 69460691779787090 127019519669508494 190636419727464034))) (.seq (.seq (.w4 42997018800233626 59048385059429034 116601728790234186 326583439942815402) (.w4 131665987251150310 354029144328840086 265089884904302058 228770649290378574)) (.seq (.w4 102811649449855106 102247630302678422 325317734545168934 220898146147440014) (.seq (.w4 128988899736750006 132057569017531930 247496839866811186 265089884904298630) (.w4 349247037562752334 326617614922586515 0 0))))))))
def a4 : List (Nat × Nat) := [(934,628933991856119936221316505617),(855,4564094343741743339124969687343121),(345,10466030398467838786392801558233105),(297,3164288658403023566236820793696273),(20,2914932367207843471377),(256,16617053867812439493242994940925034500),(810,5172611198297207600895137678491694),(2475,4928762810127513609357014966290399709421084689),(7,60754536646196036374986780),(2486,21270183429376608621282653506986311684),(701,3102125706193083609204890541639617813755823112522822836381),(686,5152356027303539920137312197247004),(1628,5152356027001308465233660339650591),(1999,305331078339572540745247682692533933768693663222169617),(2281,5152356022769957244979025671454748),(2426,14795378728736742695069),(2515,61662633125592242873155612),(2472,1351892185532760852433723441180),(1636,737774545069313076472694959017507299098685),(2320,4383089)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249605548731859101 130678587024146846 86344938260207682 49330274438286990) (.w4 131807304333067338 321096318656914334 72553729547112110 73116559351024962)) (.seq (.w4 60448587445636090 228771907710420678 325317734497458726 196405089998543246) (.w4 320531968526716574 228075903991879606 220891364301809130 349248167255019146))) (.seq (.seq (.w4 50602738884250958 131944030295625346 38633946252910690 217794954868624586) (.w4 228494345652604578 321092612009039990 196405360679128750 320531968526716574)) (.seq (.w4 228075903991879606 220891364301809130 349248167255019146 107737672004603214) (.w4 321129883677690810 131100799450158953 278734601011273134 281405426200806242)))) (.seq (.seq (.seq (.w4 52144878087379886 86345152888898542 227644723513724582 301533816267146034) (.w4 132092898423014046 238342959024900930 269304253021489814 104366646697600218)) (.seq (.w4 83248142160432118 213578920431912638 76641984477335174 194294294075608658) (.w4 193871793824929418 130963193096900254 119848629542791010 299992635109903898))) (.seq (.seq (.w4 30754703893791390 343586198566404914 60449287523866938 354034933944747862) (.w4 228071252543081862 349248167255019146 122522405469752654 114914523927054263)) (.seq (.w4 228071252526702054 119848629542791010 228207699326705127 99297850968312390) (.seq (.w4 110692871505513246 69457960172718018 228071012090056090 269305206522842382) (.w4 265089884904295962 69495875938232006 325739736546740961 201612377285666442)))))) (.seq (.seq (.seq (.seq (.w4 125442421871024466 191618095574489286 95070808418489674 278599605832589298) (.w4 49190868221362658 60728232668237186 12596398520338094 325747407522040546)) (.seq (.w4 192605177834310430 198938351993034190 64390023092702478 23573634820540102) (.w4 131809812824261706 269311571644842374 201610470196320594 132092266919166826))) (.seq (.seq (.w4 354732835984967606 349248167242700934 211953735011662 257484970907599630) (.w4 26248407036405482 319969314860371586 113368052138183018 193731060636519054)) (.seq (.w4 114500772364094794 64395134033136010 228069131000940230 30754729830193286) (.w4 299990368245186814 349248167223165318 201610470196317518 27514185441778723)))) (.seq (.seq (.seq (.w4 350514572566660070 319970680564286118 201750820976269606 23577560237806946) (.w4 275638380304204650 265088841118064974 131665995699267270 26818846527821410)) (.seq (.w4 226520992861589158 251290498538081922 261845806025350894 109009901470029518) (.w4 60448621762907262 212305621573372758 332074113155016234 3448487245972554))) (.seq (.seq (.w4 61019483070072614 332502703710473398 131802777534145302 196405042868329958) (.w4 201610470191338878 354732835978156370 127019240730598766 269340111722056974)) (.seq (.w4 35824410440307977 17522090357227522 300265233401587346 23161704335869270) (.seq (.w4 198798662479318406 127021735903958554 30761966792681182 269305176166573546) (.w4 300302273268096366 330426241656104109 340799206137472817 131811045502815894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 269305176466072750 354732836079081606 127019240730598766 253089408246680846) (.w4 120685426364196554 229191899627069750 198938506643967658 341500861996011034)) (.seq (.w4 58482579074909562 265079766090190510 219870172467898054 66358260797213934) (.w4 102537054996598422 265089884904297826 127017947728907598 341499629636098386))) (.seq (.seq (.w4 19045043745656478 26537686202389726 337427601005150970 50314066737040878) (.w4 34974809929090010 119703425055654450 49332207280784262 132224655056506526)) (.seq (.w4 265079765949685222 228068130071842126 131208608532473542 217798893498731126) (.w4 64108539531693734 349669275639418058 291687268749092214 275640454765151838)))) (.seq (.seq (.seq (.w4 193590409038997194 354732836052080002 341500861996010766 228068976159952262) (.w4 49332172931402502 58482579074908818 132226527799745902 57492330547224038)) (.seq (.w4 212584390829344350 94225786538102254 217793490429872146 85641980798242470) (.w4 60449562411992862 349664422355474794 131100980053871686 192602897120953130))) (.seq (.seq (.w4 193871802412242382 117596997107912010 121818717950772102 58482579074909562) (.w4 265079766090190510 228068130071842126 27489666639668934 17522090289464014)) (.seq (.w4 56930047276420414 635077512726034 45950796390794202 3738470807577082) (.seq (.w4 352626188811968654 198795385562015434 31739956679218710 131661426060494054) (.w4 269305219144160866 23158276947249306 122515641103228270 100845923703819014)))))) (.seq (.seq (.seq (.seq (.w4 98026776694823262 349671006759749294 196405317746232070 77484206077578510) (.w4 99336140580523546 104226596604287289 86485203137792314 228068130101073846)) (.seq (.w4 349248167255019146 99329199819263310 99300079835490045 349248167112412830) (.w4 269305219407744334 127018531949153031 237603014535489002 96619461971610830))) (.seq (.seq (.w4 193731056275491230 265089884904298834 131804534164367046 349529963040180998) (.w4 120685950371438906 285627602552825466 60169285685676234 102114842531532158)) (.seq (.w4 208791737239672918 199079171111193806 269305219277459102 127017947728907558) (.w4 96626969568155986 349248167255019146 208822278569397582 22873868414551001)))) (.seq (.seq (.seq (.w4 79453985458425042 104641511694337734 228068976159952202 354732836192717226) (.w4 31745793446842018 58197899957446122 349248167119097514 201610470261722798)) (.seq (.w4 61293281883950414 346568103110838166 119135102206152174 34411374810562946) (.w4 77479640398370450 350087158933556762 99294320601927306 29494925578150534))) (.seq (.seq (.w4 208788094856137402 269305219414957422 79344416412733086 290139955204001429) (.w4 299137533683374382 277467516855324034 266775092722998214 60731041671744502)) (.seq (.w4 202875496866973366 193731146527348362 31742374745544070 118436749114279142) (.seq (.w4 87053096614431990 354732835956664030 341506509940919970 208788094856138266) (.w4 132226527799745902 219171673332456934 79309601327621226 73892490))))))))
def a5 : List (Nat × Nat) := [(2515,309519164890677054954843398161),(705,7527176895216380117020),(686,7527176895213896826908),(1483,9334971346132874657820),(743,18189408501513459433500),(1913,15680651307488960413724),(563,1483636042727872211833227480955741121704466493370293100572)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211607032236025465 77478643971328926 131803606450120414 194294843743996678) (.w4 354732836079080910 127054425102687598 34695727328467501 311104244566270634)) (.seq (.w4 228920187180616914 60731217884417382 22873404782484930 193590293017339614) (.w4 228071252543083906 117456259619556682 349248167042941770 235809597329214798))) (.seq (.seq (.w4 193731060559971206 265089884904298834 228948271969019590 131666906410327833) (.w4 265082935552841314 327956563524789958 261676186018843842 121671585215219302)) (.seq (.w4 336436648955420990 86069690999571962 60167138262584978 66360609918486222) (.w4 213154122393782098 310967703248375378 327992751788071274 193590409065336054)))) (.seq (.seq (.seq (.w4 131665987210122626 29636066885834338 349248167042944682 189230779819199822) (.w4 119703300777378762 102108137246917450 348404369362060974 26814518171081734)) (.seq (.w4 23296089498788494 66508245142143382 202879246505551582 201610470193829514) (.w4 265089884904298834 127019167502509766 501894098161322 38643180400091410))) (.seq (.seq (.w4 301567054939756050 268319957975374381 228910313226047122 49337691934493446) (.w4 201610470191338878 29636066885835090 131802459605372442 99329139896687982)) (.seq (.w4 114774323105438073 26811279781072530 354732836079078714 268354863411436910) (.seq (.w4 95350084519535509 268325519881997906 23434593642417838 193588446385606306) (.w4 228071252543083906 349248167255019146 82518037471497550 214839768223123762)))))) (.seq (.seq (.seq (.seq (.w4 193731056333039334 43980845410847495 257480302540292098 327996024621698290) (.w4 347133024409027374 128989462361735546 99293860908571970 252414710501017382)) (.seq (.w4 316033071807399622 202879293750189514 228071252543083874 265089884904295754) (.w4 127019167502509766 316597201911391966 275608466934800834 70749122402626))) (.seq (.seq (.w4 94227753705079778 58485705715158678 44125225070560634 128989466663256442) (.w4 107881789613086638 202879293606266622 199079244132324706 354732836054437534)) (.seq (.w4 117449091522436462 320536615819611674 107914023496781486 131381243662116673) (.w4 23434297222177434 195840237612502694 99716026042879342 228494946763607246)))) (.seq (.seq (.seq (.w4 98167527245683086 193731352695736902 228068757291341190 131665995772798662) (.w4 132226746627200610 66361018056746819 320536615822886598 349248167255019146)) (.seq (.w4 230743147606379854 83388883940845379 230179205519542595 61012697037216746) (.w4 203020018256644418 130963193096900254 119848629542791010 132233554159275274))) (.seq (.seq (.w4 91694482019424670 26819771098795330 131811444778009978 116464208064222654) (.w4 99153308012580082 213153899226536054 285634405810641002 66220112960232898)) (.seq (.w4 60167138198620734 78745040710207166 353609925330536646 230743147358004118) (.seq (.w4 196405042868332254 201610470191469954 265089884904298834 127019167502509766) (.w4 28642877173835487 230780213028523330 93530538689107985 230748773934632590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132228846879709546 194157009748036810 92256131656386874 250163301527526378) (.w4 60173993020427102 268041287706806462 62702135449554162 263534501104256694)) (.seq (.w4 192601213655783058 213150862464063074 60730247116167506 130966916968548550) (.w4 349248167042951010 343333102713539918 131949004162538870 321236841515388590))) (.seq (.seq (.w4 201612377182118842 117456259619559762 132083036924480806 119848629542784538) (.w4 107033434810262459 115903998309502342 201894083995173606 116043975646713486)) (.seq (.w4 321798760454359538 120690163821645038 196401568090103734 108581590149044358) (.w4 67204064180243346 268036953958189370 202879293789900042 119138027136157474)))) (.seq (.seq (.seq (.w4 201610470300517334 228915501379945290 79166699302358434 228071604727906682) (.w4 79025953051577590 354732836192724602 349248167036128794 352231404309838)) (.seq (.w4 300975530578876738 299137533656637838 131944919476536698 122659706907068278) (.w4 131665995772925458 79166699302358434 62702135449554162 263534501104256694))) (.seq (.seq (.w4 192601213655783058 213150862464063074 60730247116167506 130966916968548550) (.w4 195840245900846946 119848629542784538 55239487854386243 300976467021726014)) (.seq (.w4 71590704652282 220047085392960814 29633008870302866 116460677670833834) (.seq (.w4 116748251564150354 192605448493536914 131665991477827922 265089884904298082) (.w4 97886799468498254 102388543634081462 120684807945389858 196401568090103734)))))) (.seq (.seq (.seq (.seq (.w4 61017374275475590 349250761407662282 82264294164829843 226379280319057542) (.w4 104223783275538150 60167138217625334 78885765331093174 201612381597410938)) (.seq (.w4 193731056336573794 349248167255019146 350123562973334862 251463418160947853) (.w4 78745856753735969 251431511146702478 228069117929262758 320540313570053658))) (.seq (.seq (.w4 130818976620414582 265089884904302310 251468859971151558 58198604594217941) (.w4 128988160998155919 31315059753422482 130962145117408582 79025953069797038)) (.seq (.w4 78744460934711794 232992988671935355 26110633175355026 249323137395137910) (.seq (.w4 201894084087057810 310965397018711422 29635839241553526 117730944254021146) (.w4 201610470336175470 212864180129102 131380088483546714 272967155564612170))))) (.seq (.seq (.seq (.w4 119141892550237086 120686109293094542 285633641174468906 88738300058733590) (.w4 60448587403954490 220889895376193738 201893856428889702 193449671560468106)) (.seq (.w4 201610470196057474 350369969758735634 127016487661670026 349248167047661174) (.w4 352448056196009294 76916973726925702 23301552667823598 58195855635192146))) (.seq (.seq (.w4 214811349746916718 78889562064750326 132089806108829306 127019167513515362) (.w4 114071769732294366 354732836192980614 201610109558922606 107597248290131115)) (.seq (.w4 228068581155998606 354732836192980614 114106576173997422 132089071605845653) (.seq (.w4 40049017484025850 214789280307246 105350726880919554 60165424452930106) (.w4 131810482604418834 320540322172177578 114108985508305030 0))))))))
def a6 : List (Nat × Nat) := [(902,918844835841540124),(1626,505140291044858867683011690559),(2211,21270183429376608879550579138778890269),(1906,77076548177327823784452137),(2160,23202765913202510973850790726915287621596377890828),(2487,7527176902366561828940),(2467,21104029929903494395437606555584233504),(810,1262928994958585380206960123098999037173527723191570767878)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201610470196317353 349248167255019146 117730785326599502 328703026688009950) (.w4 325740599825206334 92115669249369738 201612377182111706 349247037531166050)) (.seq (.w4 207660769044891611 70722424210917170 220897132379572618 265089884962755966) (.w4 349247037420014926 275634484972390795 199079243931525278 61012524080923878))) (.seq (.seq (.w4 94226589809056074 189225558273106882 243264935461191918 220894430799528282) (.w4 199079244100736614 228911893601258770 117448056233198822 265089884904295962)) (.seq (.w4 128992060740930894 228075783717193870 225538461898876614 353747360183817474) (.w4 306182955081597594 40182148559865422 12596406787440662 117449087087613458)))) (.seq (.seq (.seq (.w4 349248166979110266 120693190603541838 242561411498443050 243270458955601102) (.w4 34973667446947946 70396668739886 228911309409943906 199079243999940270)) (.seq (.w4 354732836054437534 127019167502507374 77057711320796434 228068581023092206) (.w4 85959443575940806 34410696061027297 201610470224103038 77057711321713994))) (.seq (.seq (.w4 29350726642633898 349248166946213402 17671893133528398 35122415038308854) (.w4 29347419431577438 2469611894178450 219517944536766 309452627785228890)) (.seq (.w4 98312134354339809 318562361064888686 309412409734008486 30755146385001538) (.seq (.w4 268326842830881654 316027892043949690 23151718537045226 122514605812679490) (.w4 199079248395704454 265082712374709918 128989500936097102 114070103103309966)))))) (.seq (.seq (.seq (.seq (.w4 131811341901175122 108722611218581899 25970093255625918 311244990730535678) (.w4 201610470032474486 117730785547587210 228068581023092206 85924267522729694)) (.seq (.w4 119848629542784674 64816259928457591 323206371690744462 105625548825893178) (.w4 60167812547152262 79026502802015934 25976643080751298 201612609015579382))) (.seq (.seq (.w4 193449585654830702 354732836047230338 125469822474984814 349247037454485662) (.w4 13162947413354206 84796941834553219 227228244889900814 83108667376995258)) (.seq (.w4 78885773903595198 67633861496743546 132083934572514950 193590408982366602) (.seq (.w4 201610470191338874 349248167255019146 350088095142317390 211489638419626) (.w4 275637929653371230 86205394830297450 95500292198957230 330526000865808018))))) (.seq (.seq (.seq (.w4 105067727068531714 220897291343570418 198797614504679014 130962385577907738) (.w4 128989500927190882 114070103103309966 122514606016895314 349248167042941770)) (.seq (.w4 57500890387811662 132229856128336226 354734992062882730 117730785328831854) (.w4 114070085926718710 121818954345293534 12602947161917834 284227769427230826))) (.seq (.seq (.w4 5703422649639250 131104540606532966 86203681126157974 119418600077461818) (.w4 120965716018792110 107597110630095458 115341095575430326 220891102401859242)) (.seq (.w4 198797614504547790 130962385577907738 117449091444057954 77057711321714202) (.seq (.w4 228068581023092206 228947331585615558 300131861528911513 117451509448900846) (.w4 227502156380537071 117451500677310266 187397740614418791 44121587225531594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8377890227424942 131665995772794210 117456259619559010 114070085926718738) (.w4 29346388612032222 265082935738437254 34807775509292742 346566878992605786)) (.seq (.w4 120691112956856510 131665914188998130 125471063720400482 350091462384617630) (.w4 127022569126822722 341819832332918126 119557465092460205 119846061235834506))) (.seq (.seq (.w4 350087983426637394 235702731025881426 255797809050100109 10633551005942118) (.w4 26951231289233062 347270132732330742 321237352333903478 130816391146448370)) (.seq (.w4 128989737121028458 117730390151989406 193449585660864222 349247037459864942) (.w4 201610470196319766 310970223488241178 302348800190908022 198802381770134786)))) (.seq (.seq (.seq (.w4 130789539892759882 352092668010899174 349381603258343193 230178221754355346) (.w4 67344990655816842 130678750359652030 128989737121810842 14285260955657110)) (.seq (.w4 29627043319188754 117451586695796066 352058849468288538 265089884904297850) (.w4 325281576288462534 267754925087197922 116747671569898946 58484614889905603))) (.seq (.seq (.w4 13309135397389278 130816391176588882 220890135901572738 228071252543083874) (.w4 118715947745086794 130962136675061410 119848629542791010 308539939748646570)) (.seq (.w4 275635713123221738 199073282784700162 4855445509049610 58484614889898083) (.seq (.w4 118715724492506078 130818130510414230 5277670878684902 131668100420151058) (.w4 352058849476023906 265089884904297850 229859665102972614 99152620798543822)))))) (.seq (.seq (.seq (.seq (.w4 28650874402966886 3452004807150914 132090312885217042 131665845451687802) (.w4 127019167603299938 130962136675061410 119848629542791010 111959732366641019)) (.seq (.w4 229760596521721582 105484794156754202 61011657639398234 198372313834129070) (.w4 99152934452274422 132086133705870982 29063165398558534 201753930619749194))) (.seq (.seq (.w4 196405042850370958 117452394207450494 130962136675061274 119848629542791010) (.w4 353292438116044102 352336454825607174 199079243933230866 61011622454332682)) (.seq (.w4 74952666206772210 100277812197137350 194188474671369486 3736168482021609) (.seq (.w4 194151301536088298 130826157939294278 352346083945023898 199080137452490086) (.w4 127019167578656414 193454421727841582 349248167255019146 201749244810562894))))) (.seq (.seq (.seq (.w4 131385087863989963 77057711513731946 116743694592841990 193871802411325026) (.w4 265089884904298834 127019167502509766 65937568547673466 196407881692022514)) (.seq (.w4 98025513983871554 62599739222598742 125475972828171069 282534255345601898) (.w4 191340640790708518 275640154119405818 10767515271108894 86342455549169282))) (.seq (.seq (.w4 130815647902799142 14286034364344094 64248572845696742 98026776694819206) (.w4 349389531783038638 131802713097967206 117451337575638806 199084002865647130)) (.seq (.w4 131668010139719190 196405072907806406 201612643470087522 4401704861111946) (.seq (.w4 288834707227743786 28648455409337974 21744506939053946 291396971787518946) (.w4 281780630 0 0 0))))))))
def a7 : List (Nat × Nat) := [(88,1272641050697427405560967585821),(2519,18777414407192454698690995668018995206),(2198,436951140043608771129501824514017068318749),(59,187851819101919932649362226787433763299357),(89,15620254562951263696283208080953679883),(2209,21104029929903494395437606554778730525),(2148,2596457938156324294590166858989597),(2501,72845307700596833524482113),(24,5537454382683289497701753563619345),(851,112163676250188),(1442,673482906796285991318915743752),(2052,58989644359469522353450749753565913150),(2149,5742616134297143570791121149455137052295249927)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190492543720038477 272647250288907522 346961007960459494 197111314924143830) (.w4 327288411675858403 44651952200289134 49048619137696974 29774923103405454)) (.seq (.w4 285769160226963994 42011615650186318 201610268388825926 192610108520076534) (.w4 55803988285523194 194013368911331330 86907329851596615 48350175852267943))) (.seq (.seq (.w4 87787686522558699 327288733692010713 220890634128398870 13449682684319114) (.w4 60309452141666731 201612372981523458 327286873949902435 220895517480650582)) (.seq (.w4 31886504179897738 54255768746361739 209777436539814998 198230077353825602) (.w4 20196935738531834 40041076046759166 493704360297482 276479133029040134)))) (.seq (.seq (.seq (.w4 42292528186203710 187256934133337354 189403254008911054 51272803389742657) (.w4 318425334143976438 310503551602459990 80575013765087622 60308829330154438)) (.seq (.w4 261390866935384946 13872092662826730 345727445114847627 240310595009585542) (.w4 120126209068568534 119989272427697678 199078947823878250 26961345946625635))) (.seq (.seq (.w4 60168615698042170 60307858538432170 262125429691976422 322220345809898362) (.w4 142641106239038562 346149623031207450 345481411998455962 140954742914096241)) (.seq (.w4 28500219921501934 34983808093326658 126312834531917826 77486538053193570) (.seq (.w4 83251986170448018 60026374971131938 275634484869931974 60730388850877562) (.w4 199077530451778470 142502769512490878 119700895628203262 268854330313614802)))))) (.seq (.seq (.seq (.seq (.w4 87891804999713154 157138720916575054 158827497763574578 160938504256164598) (.w4 163049515043721926 197530143858561682 165723424246272610 167412252633142762)) (.seq (.w4 169241758379086358 170930548111380950 173041554603970970 175011823608205674) (.w4 177122825805959470 178530149151478010 180500426745254094 196123700997722290))) (.seq (.seq (.w4 198938506619196170 60168194857047286 96762961192224426 36531379291489982) (.w4 61012697245621914 142644778404873922 198654630774515582 148412232128073042)) (.seq (.w4 146019617514131562 144612195549253670 143064035766243330 142501068682760154) (.seq (.w4 346152212949177598 325598960536555855 181626485580175958 184864319680615502) (.w4 185846501393109314 46237927963302154 305057235641369110 186125373638908698))))) (.seq (.seq (.seq (.w4 1337253148033710 1760771240690830 633320845546670 45389238180053002) (.w4 186547817882912026 300694425101865894 259028848595244738 338268160473896122)) (.seq (.w4 198938506476462950 327713007804817398 255511527959888910 322220311449111198) (.w4 119278665769618698 3730142591910710 240312850041216666 355721601819282226))) (.seq (.seq (.w4 119982374762518682 189085164445175766 243124373176690286 344033067358159234) (.w4 40463795549439574 293508047003779438 141515854570529134 257341918513141470)) (.seq (.w4 122796978423008602 3737057581406514 188805411750087950 112809508644263162) (.seq (.w4 60731411037490014 60168194940148646 61012697245615786 122519566489290434) (.w4 240319172313680650 119989564657968070 189085164445175766 198654630774515310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130120305667771595 85782602373863470 104359826246012038 60307858538433466) (.w4 60026374971137118 327717152582339994 60731351025388890 61012697245621158)) (.seq (.w4 142644778404873922 120126209068570138 346149623031207438 66930714384633170) (.w4 225816089865554386 196965986985118334 234542058961180102 226947697747626810))) (.seq (.seq (.w4 60454351249804126 255511613853468338 326301698611415710 322220337219701478) (.w4 355720077182180014 142502769417984154 122515645395309822 126877197361515047)) (.seq (.w4 77478326064028163 117736416137550338 198654630774515582 74527587916293742) (.w4 106468354662534630 123081593234858646 237779901747104974 246230219832363646)))) (.seq (.seq (.seq (.w4 85781734768187034 111537536961023110 60026375114000062 240319172313681194) (.w4 119989564657968070 189085164445175766 198654630774515310 120404903881574254)) (.seq (.w4 97180741306748490 332776580910884238 324761755396544018 97604573019833358) (.w4 98174356241450686 240319094751037126 221602031130709974 189085164444781910))) (.seq (.seq (.w4 116745442521851502 330244494949188674 62841524304940614 60730543420016606) (.w4 198657727570844582 61012697053465942 199077530528057026 91449953480156782)) (.seq (.w4 72272653850054121 73261196438217898 75929835686266618 221602031177238206) (.seq (.w4 98168059699336718 142647277832439494 189085164582147610 121670627687565319) (.w4 356005752828005962 332775996800568854 3170083451374118 118434159313880130)))))) (.seq (.seq (.seq (.seq (.w4 355721601819281146 119982374762518682 2754944627707862 14572405452119706) (.w4 99438823682450070 127864176566013438 14567358719665394 73257425654453850)) (.seq (.w4 355721601819281146 119982374762518682 119426322474274774 28922423615229222) (.w4 189089227301389126 130499706900387354 135988494926022274 189089227615176346))) (.seq (.seq (.w4 355720077163701474 346149915068143770 140809637494822491 58618978655699903) (.w4 93808877193102270 128427070737288078 312799416852354654 261845303407480214)) (.seq (.w4 234402596987413618 342064284421658202 240319172308960474 107737624785126414) (.seq (.w4 249036839029639894 60026374971137118 119983057610154950 122803596891721118) (.w4 198654630774515582 275634484870063726 107142558220358910 278031012167879566))))) (.seq (.seq (.seq (.w4 202317971627511190 105064763743868370 36528712187323506 114352187948862258) (.w4 103379684805510846 327717075019957966 122657069888900434 189089227302309134)) (.seq (.w4 221602031076316698 58662911929158998 82691037623421925 278031012418358158) (.w4 113789993912176482 312795065979968638 100839525174420494 60731715977153526))) (.seq (.seq (.w4 61294331076352934 119988709954356938 117589914717589462 199078947823878250) (.w4 355715790798393246 198661528397486234 116463916142339315 254385679740903190)) (.seq (.w4 36529863061350266 249036839028197694 120125508863993726 60026374971133266) (.seq (.w4 142507270564684742 8937790439230734 199078947823878650 316733405037240031) (.w4 278001390860573790 122374615655847790 280849910973801258 8254163326634))))))))
def a8 : List (Nat × Nat) := [(826,23097932889660990354463543315879141393),(1842,90060105654308753200425157615565242507),(2465,38387564173817734320209931),(1400,148707174102148001874870476),(694,19849827159872344907938),(2001,2832537684720629075940323714493151263328673808),(617,120899998421871494597582987),(1594,63143441311189645343541446554518249517),(623,149916210557188875593719953),(862,2441061509826175053),(2154,3911146635123558162439),(1432,4077190230674899290178544202760326),(1378,7416460415174062514315),(226,91278068610803380607246343),(1345,155659790939210994391282324876760718986138281471688709),(2135,2292164843116717188181831662673925),(341,316950433158348374693212692485),(2206,2877984835315072901125),(1435,90060267916052697854008130868805320762),(442,8681468068493363687085689940451467),(98,39879659445429189559784276979750264849),(2456,34155733428290279960739871),(2454,30907816758702483026119497117327695903),(818,189337630545428706541922291504429828378047128631877663),(1978,2821350558634892148208075340013543005807550494),(1664,68009456776071499336613904),(475,557121679857592989083452555292),(649,41874475074005071334815372136572747788),(202,4563938325513323195819890634375185),(208,5152286696917392575496761721233438),(239,76775940139505788882845761),(1430,67704605595282850580013087),(416,348491518001410910536053985683523905265695),(2364,348491518001445587666495266610428470894623),(2250,49331345297138567313052935997217766878753903411324),(1921,302400266821407457340570731463181358995435634098204174964087452158434741410125055286106979581879950630943)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140668908716887825 140809650303602598 112808430878660186 249036839016270074) (.w4 103373517056576850 142647277832701646 332211870083518418 221602031130709410)) (.seq (.w4 201370725121461590 71883856235272465 355718105680127421 346149915068143770) (.w4 189089227302440918 71848988801996314 112803637614025234 348544152215719206))) (.seq (.seq (.w4 93805446858351966 135747748074035894 326025184363744398 196123696718357178) (.w4 240319262454781334 80856004295329758 96342410780412630 61012696997889718)) (.seq (.w4 60168194940143298 199077530528057002 244957260118167506 221602031048134498) (.w4 348582137941134678 107175267493415629 339918721739327790 252697955054191246)))) (.seq (.seq (.seq (.w4 270434473454803998 196548473171807982 275637740474803890 97603915733469574) (.w4 103379684805510846 327717075019957966 142502782323854674 355718294866040062)) (.seq (.w4 346149915068143770 104081306431039155 138559530018742062 95352541091532562) (.w4 140952887732281106 244957895651952278 99997428116562958 119986308824108210))) (.seq (.seq (.w4 61294330888128174 60307858538432202 189085164392620998 122803596891721118) (.w4 120126209068570138 75546991147816462 138840395174055489 113089630868806326)) (.seq (.w4 312799017456438186 275640304623883742 112808430875911266 99996964111584246) (.seq (.w4 60454351249804466 60870825673426610 60026374971137118 189085164392620998) (.w4 104079347745230162 355720077358731194 346149915068143770 196548473171774607)))))) (.seq (.seq (.seq (.seq (.w4 60731204885482638 61294331076352934 119988709954356938 141235839985848278) (.w4 355720077358731194 346149915068143770 3870961998662799 199078947823882198)) (.seq (.w4 136025439198419375 327711478840629678 249036838998444422 142502782323854674) (.w4 221602031070811390 240631983384235350 270465637736980241 196544053671961273))) (.seq (.seq (.w4 270431321084074414 113086684614823382 14992852630835130 75507468591892122) (.w4 324761755242665562 60731715977153526 61294330943970214 60307858538432202)) (.seq (.w4 189085164392620998 355720077163701474 346149915068143770 278308479975462491) (.w4 48203296491120030 271134239634167466 138844591167965846 275638346029800966)))) (.seq (.seq (.seq (.w4 60731715956974606 60449691265473446 142501060209215154 134759888351728894) (.w4 355720077163701474 198661528397486234 72196308379039 142647819212096146)) (.seq (.w4 134756229039590770 221602031059674338 275640433612623190 128389602519880958) (.w4 136031366248073818 59888038586158146 141656394776379498 119986042782032994))) (.seq (.seq (.w4 60026375138771982 189085164392620998 355720077163701474 346149915068143770) (.w4 775462029594014 283517188564656114 17241023407268718 142643210626995730)) (.seq (.w4 189089227301388394 47790720948868634 245942383738298874 13309208264772294) (.seq (.w4 119566235419741974 281272411131808346 198938506737290306 36528712187323490) (.w4 60731715983444982 198657727570844582 60026374993808726 96336676999596922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142647277831915190 122797111592429166 338826330051909210 199078947823878250) (.w4 306069271850164895 216386252957358549 306037476007552146 327716757364346802)) (.seq (.w4 60731411036703582 326301707201616806 322220337219701478 355720077182180014) (.w4 142502769417984154 122797120372020478 338827313731669362 118713138759508639))) (.seq (.seq (.w4 2612442004127746 123501030920094074 31465679993506394 331369785858924346) (.w4 198801217927319290 327713007804814870 107735662103831566 355721601819282326)) (.seq (.w4 119982374762518682 61294330888128174 346148205859374794 201328724562743250) (.w4 117596511679874710 199078947823878250 304916914773197571 87049729360072406)))) (.seq (.seq (.seq (.w4 97046003983125806 104360135508304994 61294331064157886 61012697245615818) (.w4 142644778404873922 198654630774515582 121108270511755218 199078947823878250)) (.seq (.w4 310825308073271623 105060683494001966 38360661589950466 299704250299262842) (.w4 85783607413637994 103374663857145634 122803291974600398 275634484870059610))) (.seq (.seq (.w4 249036838998448698 198657727570846818 346149927974014290 299739331755446226) (.w4 105068611943605285 339955176365034798 124063895099219378 85780613920400326)) (.seq (.w4 236227988127549218 327714841636571386 119984771375638398 120123795288035286) (.seq (.w4 199078947823878222 279719891158540794 87048501243874866 97046003983125806) (.w4 107737671958733922 103379285198179222 98174356066469582 240319094751037126)))))) (.seq (.seq (.seq (.seq (.w4 120126209068568534 119989272427697678 3735687504924066 279757017885646490) (.w4 122379237129659433 141377866080784150 236236410581097618 3730370501738574)) (.seq (.w4 275635485790381154 60731715983445126 198657727570844582 61012697053465942) (.w4 199077530528057026 122799229011306094 338827313658402394 210760610376876803))) (.seq (.seq (.w4 100559287051033730 240313494178175406 249036838993857374 120125508863993726) (.w4 142502782323854674 121108356411102462 27102306697418330 231304718669749379)) (.seq (.w4 331791590298557262 107737672229919874 103379285198179222 98174356066469582) (.seq (.w4 240319094751037126 221602031130709974 189085164444781910 201328724563011182) (.w4 15555449441059586 17243990986130010 279860436518633582 118714745263033950))))) (.seq (.seq (.seq (.w4 245948813577620546 275644496419688058 107737672227169378 249036839029640086) (.w4 96336676999596922 98174356065683126 240319094751037126 221602031130709974)) (.seq (.w4 189085164444781910 116745442521851502 141379059953733207 114359120164884054) (.w4 221602031177238206 96338472350717454 142647277831915190 189085164582147610))) (.seq (.seq (.w4 338827313731669410 270431053737460482 117736900196667314 271134579109339798) (.w4 324754823385909894 249036839029643950 120125508863993726 60307858538433874)) (.seq (.w4 346149927974020038 121108356264824786 93242457153836634 110418066786812310) (.seq (.w4 21190138251775406 249036839029646350 120125508863993726 96336642638810450) (.w4 299745499208550070 0 0 0))))))))
def a9 : List (Nat × Nat) := [(510,740492650228083076602743365976543116501022),(582,371193650205779845283354990319972879973422858904117360),(2476,348491518001477774107516686497575848124446),(1643,51986725175805610016759853),(1921,84747493579150823226265802272274636934),(1430,1008877240333213761),(2407,631401408605605852599923875905),(2267,23879126028744341265424415),(2174,2914932376554564739089),(1678,348491516642360711958131209154798473814047),(192,631401408605605830059801190431),(917,2854842513473736497572280731161069531051696158),(1824,5172440344133010908412228695236653),(150,46590427307574114828669247601182392678300600827934),(2129,12857067639468417485500679073168298569661984557014757702615044)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 346149927974019397 299739413359824850 123216373285201341 120126209068568170) (.w4 275638724215641614 127827670473708798 14289096609696522 3176100714712338)) (.seq (.w4 60731351070737038 61012697245621158 142644778404873922 120126209068570138) (.w4 346149623031207438 231305834427551058 324760028894924230 355721601819282610))) (.seq (.seq (.w4 119982374762518682 189085164445175766 3176967168304750 279719990912418446) (.w4 355721838265043546 346149915068143770 199078947823882198 27102306697418330)) (.seq (.w4 289578246678813827 17804462657700482 123501236991755110 271140896953798358) (.w4 256779492557131514 198802042490913538 324757520549352982 114352334134117390)))) (.seq (.seq (.seq (.w4 60449691385661118 61012697245615794 142644778404873922 120126209068570138) (.w4 346149623031207438 338866831652621650 17241023374107093 275634454871736430)) (.seq (.w4 320284814631310590 107321674367700437 136031056847769206 245802333537772430) (.w4 122513785380210310 104360135715399070 262131172062989490 322220345809898362))) (.seq (.seq (.w4 142501060020872290 199076924946978046 198654630774515582 141768176540919406) (.w4 245904498927273606 128397075667945898 117727345069728938 240313064850399738)) (.seq (.w4 64248826008766498 355721601819281518 119982374762518682 322220337219701478) (.seq (.w4 2748729999691734 27133226287832730 304774545342274257 138838359352740550) (.w4 58477403648239114 327715653460889334 104360135506856798 103379285198179258)))))) (.seq (.seq (.seq (.seq (.w4 98174356066469582 240319094751037126 119984479244193750 355720077163701474) (.w4 346149915068143770 334850497339922010 331791590428318550 60731514116705118)) (.seq (.w4 326301698611420070 322220337219701478 355720077182180014 142502769417984154) (.w4 269199292633650430 117730892898963017 124914028110488926 136311316380458466))) (.seq (.seq (.w4 73261196650815338 75929835686266618 119986308824107962 322220337219701478) (.w4 201328724583976918 135037703884050358 221602030970537594 198661305269685590)) (.seq (.w4 241617158541352602 130538266332302921 306044043031806358 124905223145464470) (.w4 135037704053793238 27093776891449270 240319262454785438 64248826008766498)))) (.seq (.seq (.seq (.w4 60731411014290422 198657727570844582 61294330943966550 60870825673426634) (.w4 346149927974020038 201328724627361746 83952478240941471 203864812661711866)) (.seq (.w4 107177745932952726 240312437816369978 107736709957093694 95638920954447982) (.w4 103379684629481134 327717075019957966 271134359842393478 249036839029646350))) (.seq (.seq (.w4 120125508863993726 142502782323854674 141908463192577278 30198080546342522) (.w4 60731716188708378 142501060020870054 199076924946978046 198654630774515582)) (.seq (.w4 208407376203425390 293514974780129645 317433501902638658 32022101601488502) (.seq (.w4 36527144407074426 97604736076947098 103379684662647902 338835504103753422) (.w4 252275618235876186 60731303793204054 355717719226653606 119984771281131674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142647277831653038 189085164582147610 120826557945583194 10633568273767038) (.w4 201465966036452282 128714489800491010 2322587613079118 130537196873515098)) (.seq (.w4 120261161036877278 188800262128475138 83253558275544314 97604736065801350) (.w4 255516510110288994 262125403921386142 322220345809898362 142501060020872290))) (.seq (.seq (.w4 199076924946978046 198654630774515582 86627641564407406 210297970347812254) (.w4 3166664367735446 124767762838257918 120126209068568430 275635485810300430)) (.seq (.w4 128394193839920382 210333969611957058 81138243867974842 269867743917181190) (.w4 201468890820974354 107174855346165202 333056243395796958 324755471754794786)))) (.seq (.seq (.seq (.w4 107737165186800302 249036839029640290 78744508134131382 262125403921386142) (.w4 322220345809898362 142501060020872290 199076924946978046 198654630774515582)) (.seq (.w4 118581674260637294 59041169645410083 239046079508022159 196823905236231470) (.w4 61294330888128174 218358393337382602 317296582666689482 351636237756991794))) (.seq (.seq (.w4 10633568086597386 97179237986009226 2322587613078642 130116122282099778) (.w4 324761755467976146 112803714776898222 249036839014041850 60026374971137118)) (.seq (.w4 201328638684636102 208362828930682150 221602031059674338 189085168864925198) (.seq (.w4 351671465104840218 59324654846021237 122803597036428954 120126209068570138) (.w4 141478889153566222 82828322224277114 355720077163701474 346149915068143770)))))) (.seq (.seq (.seq (.seq (.w4 118718360661104418 329540421828281346 261845209100783166 97182304706569370) (.w4 58335785595768758 188803650744291250 83256135255921914 60731715977153374)) (.seq (.w4 326301698611420070 322220337219701478 189085164392618670 338831647278959954) (.w4 122803597054378894 120126209068570138 334930769074398830 329687245252529729))) (.seq (.seq (.w4 38212038507695574 102392881805075758 326307466753018582 322220337219701478) (.w4 189085164392618670 199076924946976082 198654630774515582 208403179945666158)) (.seq (.w4 63404590087480365 355721601819281518 119982374762518682 189085164445175766) (.seq (.w4 344315679706818158 334040430805845290 28649341023094082 128423364001080774) (.w4 262129338231232022 322220345809898362 142641106239038562 120126209059655634))))) (.seq (.seq (.seq (.w4 3730709638485518 199078947823878398 77483981394510698 138848263359628698) (.w4 23718594099356786 327709026249541262 73256403385918478 95634785028998846)) (.seq (.w4 142647277831653038 122803597036425170 120126209068570138 86489330867443214) (.w4 252237488596129570 252310093728390854 128282613673042221 218217068507234650))) (.seq (.seq (.w4 60731350926697514 61012697053469606 142501060209215170 275634643677810034) (.w4 355717972700763390 346149915068143770 315603819794171291 77479674851692094)) (.seq (.w4 50461315305114898 98174356104877302 3733239317464774 328274424307719834) (.seq (.w4 324756064433934262 332211818499480238 338828142707805810 262127319608268578) (.w4 226976250565430138 0 0 0))))))))
def a10 : List (Nat × Nat) := [(662,3772954085410607762566540912074782),(1987,2843673082402676570761054537723937168707559469),(2275,425889155360966148282579804205),(214,76775940031380364894732353),(2165,5531254565024874585654499620881537271734747281),(1912,633902075796062853645053059149),(2407,774690059709947969),(2302,42540427911502139275585335930718380109),(227,74962256154053241779847233),(588,47757883118097560391753793),(1480,6457009015068486639681),(2498,631417428606939394391088422989),(168,6456941452277983060033),(1792,49331211462722527596838017587612891969558806577264),(358,23386869869015720650684251239890491429072186884155),(1612,558215003681247667474382989873897158553459274676049810606627344094986437185707362734338785284)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60449691458935089 322220311449110194 142645044449315830 119984479244195354) (.w4 120126209068565154 287991012577973774 492918401865566 13299772133155118)) (.seq (.w4 226941203819204158 188805407391154282 95633358945459866 58340007818628966) (.w4 141378141012037550 86490885632623502 122799602734802334 61152309244927258))) (.seq (.seq (.w4 60307858538439778 107744380719531694 199077530459899582 23717928423591890) (.w4 198654630774515582 58340007840392814 86483910531289006 249036839023482658)) (.seq (.w4 60449691209631406 61294331076347570 119988709954356938 332216611684028374) (.w4 221602031130709410 201335540749372758 196969280226567582 234542058842688614)))) (.seq (.seq (.seq (.w4 270430556450527086 80856811720608554 60026374971133106 322220320039307954) (.w4 315575792011775346 268741337257545066 346820558125206898 325744839068814682)) (.seq (.w4 70693264493934 13299772374983130 188945840000931346 114352333911434254) (.w4 60870825673434170 201328673135469510 249036839021517666 142501060020872290))) (.seq (.seq (.w4 275634489085333426 141231849960314110 31460903993025762 221602031139360534) (.w4 304949015562620246 261992517652651273 304911683471869678 255512352593611070)) (.seq (.w4 130113639844088478 141231849960315402 246652586642837426 201335317420116922) (.seq (.w4 61012697245617570 60735560182073026 142647445581929382 119984479244195354) (.w4 198654630774515582 28648223496054382 122374615655973370 120970294376696427)))))) (.seq (.seq (.seq (.seq (.w4 93810119586942274 2612441775145262 117729273508200682 234542995070722522) (.w4 141372587320479670 32022088830226198 188945840000931346 275635485790381154)) (.seq (.w4 249036839029640122 98174356065420974 240319094751037126 119984479244193750) (.w4 355720077163701474 346149915068143770 31496372034147930 107735507342662657))) (.seq (.seq (.w4 60026375114000062 262125412511582898 322220345809898362 142641106239038562) (.w4 346149623031207450 122799521048238234 130218322415261274 136027105598449106)) (.seq (.w4 59322653310259134 327708201674016382 249036839021519886 60870825673434170) (.w4 142501060132938694 122803596972070142 120126209068570138 338831647488546318)))) (.seq (.seq (.seq (.w4 261001590268204834 124627368916886326 59041904043823038 121809462309619350) (.w4 249036839014042462 60870825673434170 142501060132938694 122803596972070142)) (.seq (.w4 120126209068570138 31460972920509966 101264215872145023 128282222875967626) (.w4 22598638385833318 141370903725408322 275635348164906774 249036839014042462))) (.seq (.seq (.w4 60870825673434170 142501060132938694 122803596972070142 120126209068570138) (.w4 201328673234032142 99468004483340066 30620958930968561 2326096557313586)) (.seq (.w4 58335807366038594 198795621578247594 324757520549352982 96338300696855566) (.seq (.w4 118440734777476790 112804273340613502 103377829457235246 95638920907523790) (.w4 338835336598980270 99437394276590690 355721601819282850 142502782323854674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120126209059656958 14285955758528014 275640137113337946 344288765152138494) (.w4 2604577716633846 93101218171486455 356004256895831450 122515769655502438)) (.seq (.w4 123639663787707870 198938506727067094 332211955982734582 201335119768126334) (.w4 255510776329472890 322220311449111198 208363636374185374 249036839037504266))) (.seq (.seq (.w4 142501060020873086 198654630774515310 189089227403886666 122515768875390490) (.w4 107316108263236978 120266276396794946 332355201661085286 105626773064846222)) (.seq (.w4 95638921082504894 103379684629481134 327717075019957966 199077530339714942) (.w4 221601739063627730 201328724636274006 58477386530891166 58761707900078858)))) (.seq (.seq (.seq (.w4 355996959941823958 280429437901933894 128563697853728898 336583983737143938) (.w4 58759681784483614 326307466753018718 322220337219701478 121108270322096814)) (.seq (.w4 326732419460961882 99432820214798114 332351649653784666 122803596889623438) (.w4 346147518570899326 199078947823883790 298294667815847551 335451490853659518))) (.seq (.seq (.w4 100559274300744874 58195872825019662 136027105693476730 104085515206198910) (.w4 118436955179387658 332216985326265758 73263863777004962 64248826045597434)) (.seq (.w4 326307466753017966 322220337219701478 355720077182180014 142502769417984154) (.seq (.w4 122832304744109310 30610947039239585 138846274980873734 13725880414440234) (.w4 70517180927250 240319262483612290 70863243158029326 249036838993856290)))))) (.seq (.seq (.seq (.seq (.w4 60870825673428306 116746095377982406 189089227300995162 141661527077885466) (.w4 221602031064911262 335489050535726422 271133110016746649 114352187943887886)) (.seq (.w4 98174356241450686 240319094751037126 221602031130709974 189085164444781910) (.w4 38354528363947630 201468796435863131 310822001016775802 141232713214794630))) (.seq (.seq (.w4 130261885189951222 335451954768323834 73261196648058434 107736709910563206) (.w4 60731715990129366 60026374971136934 61152309244927258 142641106212955078)) (.seq (.w4 2323339045179346 302941740975726234 355720077358731194 346149915068143770) (.w4 317612911291835711 342204656823247217 138846274780995862 76635237061564714)))) (.seq (.seq (.seq (.w4 335452130987675254 302941741095390786 102388440549625786 60730543420016606) (.w4 61012697245621158 142644778404873922 116745494061453266 275634441846587482)) (.seq (.w4 355720077358732542 346149915068143770 225815252433020223 339495959531034902) (.w4 198938506688005342 275635485663892726 211009775269123326 135043910259640734))) (.seq (.seq (.w4 71714845039861834 288021222091065330 298293121639187614 97182923121435730) (.w4 330247433734395750 117588510242710682 83256225369363986 70864450034141218)) (.seq (.w4 97603915703846690 60307858680645310 60870825673434170 355718354991260614) (.seq (.w4 142502769417984154 3170156275115630 189089227300996162 317859776330438170) (.w4 141511693048815102 317725061307891714 333657384385577350 0))))))))
def a11 : List (Nat × Nat) := [(1666,15129490815371886533823448356363118413546421528411713213855143448825348222),(2254,24181431324669138260172817),(61,702368726832641283967639474495101356711947),(870,958242971068318669500308742317),(2361,623996740579993984311484751888),(872,70923802222657),(1430,42540468436692153158680929572043202577),(2256,4612041845133510156305),(2383,77380550154824807956881425),(454,49695672236603463063290156541376944658902963847306),(2117,856692895192356314332678168602),(2119,348491351279843030874529428481466609926161),(2370,3588226699584856688802026612930244877337228768565216162353367980307479629174030093349086359027723)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85782039930938633 355721601819281186 119982374762518682 116752310195523542) (.w4 275634441846587482 317830615557543166 83256225313917342 249036838982977926)) (.seq (.w4 120125508863993726 142502782323854674 270184412102464766 305619622860365809) (.w4 198792602142573198 142643210553464342 2323338939401230 267653593887088282))) (.seq (.seq (.w4 346149915267244233 189089227300995162 22598641719678490 189089227301784918) (.w4 265898641118533146 287743543802405778 118431298962791862 188943739761923602)) (.seq (.w4 275634441846588430 219029076211209470 4434289606198010 122797111644725158) (.w4 2323338939403510 31496088426847898 31454972775832753 70396665988066)))) (.seq (.seq (.seq (.w4 129831211357380670 338829452631940606 355717985603358322 346149915068143770) (.w4 2323338939403510 99472295302471322 26952107369497557 333619283686395762)) (.seq (.w4 13731601316511746 120126209068567306 122797111782086158 2323338939403510) (.w4 99472295302471322 86630111164438749 140674509227624750 141095987443603234))) (.seq (.seq (.w4 302940478357048014 249036839014042614 60449691209631406 61294331076347570) (.w4 355724002949531338 142502782323854674 120126209059656958 298329461428524558)) (.seq (.w4 337004873068774661 36527144235631830 199078947823878234 86626420546307138) (.seq (.w4 63969305250433010 196972098695274570 138981957162964442 226666368814228634) (.w4 117588510242703910 97603765404633406 60307858680645310 60870825673434170)))))) (.seq (.seq (.seq (.seq (.w4 142501060132938694 38351062322318674 199078947823878210 120126209068568486) (.w4 287990518656734734 492974236444210 13722873910206614 136163973299113594)) (.seq (.w4 198800805617280414 355719767987525142 346149915068143770 189089227301782542) (.w4 298338528031479322 258437492703698461 210790640592296194 34979697574216573))) (.seq (.seq (.w4 290411809369555082 271275410809488238 126878760838565410 336298883792443170) (.w4 83255327665098314 103373602985937286 122803291974600398 2323338939403510)) (.seq (.w4 240316475076714138 327714841636572258 119984771375638398 142507270617239510) (.w4 196513822484927742 138980698754455522 118716403027878562 317584199266542230)))) (.seq (.seq (.seq (.w4 117455705460122426 83256225450238238 249036838982977926 120125508863993726) (.w4 61152309244923218 346149927974020038 38354528428298194 94648389963784479)) (.seq (.w4 336583386532351278 327715653635739206 249036839003031870 120125508863993726) (.w4 61152309244923218 346149927974020038 38354528428298194 334323404951823711))) (.seq (.seq (.w4 118714715245580210 327713007739413322 60730186957785406 142501060020870054) (.w4 189089227301784822 355718118579967514 346149915068143770 70517186012447)) (.seq (.w4 334326059282662018 355723508853843294 346149915068143770 38351062327955414) (.seq (.w4 199078947823878210 14285273912484503 355718243388427538 346149915068143770) (.w4 189089227300998390 239609543838635546 19775161474557818 221602031230844930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 275644934600985942 343508772247639294 97185581724800641 85783444331628758) (.w4 249036839014042462 60307858538433874 245095506482111430 199078947700024570)) (.seq (.w4 221602031065828598 270191356927216982 287743544054848901 118432072056905142) (.w4 188943739761923602 38351062247608278 199078947823878210 343476156332154295))) (.seq (.seq (.w4 62841524304946346 60730543420016606 198657727570844582 61012697053465942) (.w4 346148205859374786 275634441919598546 317583387576308990 4722872752999698)) (.seq (.w4 126877914717525783 13728251160366650 60731277894946066 61012697245621158) (.w4 142644778404873922 120126209068570138 346149623031207438 317583387505134930)))) (.seq (.seq (.seq (.w4 226628887789904534 248616683865574186 343476156332152831 62841524282401962) (.w4 75929835686267742 326307466753018650 322220337219701478 221602031078152878)) (.seq (.w4 346148201449327958 302941186751008082 188946424216625986 38357036790915734) (.w4 199078947823878234 86633623444229366 343473785379819102 64249281294312546))) (.seq (.seq (.w4 221602031177238206 142641106019620366 346149623031207450 105070505070005494) (.w4 222582550795454538 134477193605617106 94789037107646366 75931163085047730)) (.seq (.w4 96342410780412630 103379684629743286 327717075019957966 199077530339714942) (.seq (.w4 221601739063627730 38354528437210454 106192973269410210 100565171124641582) (.w4 128145355179101758 270155154694415510 102389063554114658 60731715990129434)))))) (.seq (.seq (.seq (.seq (.w4 61152309244926886 60870825673434170 355718354991260614 142502769417984154) (.w4 317583387502650990 3167764051862022 311528776615660790 189089227301003550)) (.seq (.w4 247882146805257754 127300973303630762 321655755144731527 77761591954572726) (.w4 83255924737248534 249036838982977926 78462981617682622 61152309244927258))) (.seq (.seq (.w4 119989564657968070 189085164445175766 198654630774515310 117906376390282658) (.w4 134619485781167077 345166255886113610 228631672659190610 53417764754890506)) (.seq (.w4 70516943815978 270149197639132410 198938785889855226 104360135492834554) (.seq (.w4 103379684805510846 327717075019957966 142501060020873086 198654630774515310) (.w4 2323338939403510 335453878902267546 207983926890406722 106759325713373637))))) (.seq (.seq (.seq (.w4 201328183529251962 62841524304946190 60731715986589662 60870825673431974) (.w4 61152309244927258 119989564657968070 221601739020242902 2325731418246486)) (.seq (.w4 122658796509011610 196965759309745115 269872777572322246 915860978214034) (.w4 355573266548591966 211039997980377730 80856811726375898 60870825673434170))) (.seq (.seq (.w4 302941672392559862 119566003563728434 327714575511789330 249036839029640290) (.w4 60449691431538002 199077530528057010 134058228249464786 221602031138967398)) (.seq (.w4 106795132946681174 120410973757840885 86628058319882370 324761755340442586) (.seq (.w4 60731715990129502 61012697245621158 142644778404873922 119984479244195354) (.w4 317578044733722466 355718093052256918 99457178 0))))))))
def a12 : List (Nat × Nat) := [(2370,5152195076660579739819400225103889),(2407,4685828821428348510225),(223,435606628765513661105472309645654907813905),(706,5152123275834889118721083234066449),(105,4685909887321958260753),(1927,198305497625154289469935137490844040401229032946178551598783004810),(1497,5753766505898960498307666262776275921226809356),(2119,77380624536276253607993361),(2213,631425586937328018822651133969),(1901,37781846795333716475748369),(1535,2942747647336413682408138594972772216457677689560531976220),(2440,254557465894426549395065539763017781329937),(1477,633901469340188532659852886033),(758,23386836371613039729557762251325166178193973280785)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 207950202628934617 300835161540105742 119984779944338706 2323338970469626) (.w4 333940950902447770 333906036958633397 339922565915943574 3170946547647118)) (.seq (.w4 300867641138945690 120410883648069489 130397146412027814 119416624332216318) (.w4 31458421400338846 102396206094556938 60168194940144410 61012697245615786))) (.seq (.seq (.w4 335448973982238402 71436048072730 275634441813827646 119282222154452294) (.w4 111544460576757526 119986308824108210 60307858538438942 142502782323860422)) (.seq (.w4 120126209068573710 216143368352634382 261849993572062849 137152799255234722) (.w4 318143524167156530 118712760791662726 279860144449460222 119283884265897986)))) (.seq (.seq (.seq (.w4 335456906792343318 111541793480713314 355721601819282610 119982374762518682) (.w4 60026374955402970 322220320039307954 122797807566786518 2323338939403510)) (.seq (.w4 335489063274356378 196546467421297849 105204242804968418 141374923905895618) (.w4 97604736031721862 78744508309898942 103379684629481134 327717075019957966))) (.seq (.seq (.w4 199077530339714942 221601739063627730 107004779964075350 140671262372858114) (.w4 120966944508807886 196547841925388942 240319172187195558 97604736065800582)) (.seq (.w4 78046537294220466 103379684629481134 327717075019957966 199077530339714942) (.seq (.w4 221601739063627730 137819563995106646 78185887580101190 258752145382119042) (.w4 34554701994330278 122661824566985522 78463033207759886 262125412511582898)))))) (.seq (.seq (.seq (.seq (.w4 300836618528427338 111541793289345586 23574596830824126 116187092477608578) (.w4 116742916973723778 2331031222943882 23301763353083994 221602031250509102)) (.seq (.w4 78746290601137678 61294330888128174 199077530528057034 298338854589370322) (.w4 97463049407895505 136308185341305522 30755361142411190 28781870811513710))) (.seq (.seq (.w4 355717663559852866 61719451102025882 322220311449110718 119701582822969302) (.w4 71436152278434 275634441813827646 138108198682694910 305051248396273086)) (.seq (.w4 115483851627892538 14848747898078166 298302643676188594 4577514120219962) (.w4 23292198500509266 188802963455541890 221602031250511098 78746290601137678)))) (.seq (.seq (.seq (.w4 61294330888128174 346148205859374794 116745494061191122 4859083645453378) (.w4 53411450979681250 2322265465094146 4755965639335578 71291520123869669)) (.seq (.w4 327154326932621286 136172163786544582 130397146599853406 141937873852239782) (.w4 75930110575712942 221602031177238206 60450412820108814 60168194766079666))) (.seq (.seq (.w4 60870825673426602 142507270564684742 117737142064324966 116187328603423110) (.w4 116742916973723774 3175456153075850 199078947823878210 221451398125225959)) (.seq (.w4 198800105434195234 122799224759457302 219059603627639778 4433259060855198) (.seq (.w4 4859006059348102 2322265465094146 198657040220888730 71431165745660722) (.w4 195279250241299586 141796127190614910 102390046889938270 60307858680645310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 326301698611414942 322220337219701478 119983057610152622 4436776488346938) (.w4 38360648700461122 355717869448924798 198661528397486234 3170156423741854)) (.seq (.w4 141095407483559578 333900569647845302 120126209068566502 925031051236878) (.w4 4855587541943266 2322265465094146 71184060143050394 137862319198640585))) (.seq (.seq (.w4 31458477250514074 245097834319646626 114359120056749574 221602031177238206) (.w4 60168937843398158 60870825673426602 142507270564684742 117737141801386010)) (.seq (.w4 116750278556844422 3175456153075850 199078947823878210 30505729232801182) (.w4 327154326939567897 126458566967233358 283237161109491314 333900621077220546)))) (.seq (.seq (.seq (.w4 60731204855860062 68611366023011238 98174356065420974 240319094751037126) (.w4 120126209068568534 119989272427697678 13725498167075642 4436776639070622)) (.seq (.w4 70517029274690 275634441813827646 63930935204975870 101833556782811118) (.w4 283237161171097030 130397146378079426 71143730343776166 117727327782112486))) (.seq (.seq (.w4 317302900517044350 235946401379713158 102396523720941630 60731630077806702) (.w4 68611366023011238 98174356065420974 240319094751037126 120126209068568534)) (.seq (.w4 119989272427697678 2323338939403510 335453878902267546 117588510438097031) (.seq (.w4 70863243158035118 249036838993856290 120125508863993726 60870825673428306) (.w4 142507270564684742 189089227300998390 70516159125018 120119865366486950)))))) (.seq (.seq (.seq (.seq (.w4 199078947823878234 335311035642905666 355718234627837854 346149915068143770) (.w4 306598372880720711 315888885579194278 134478898747090090 114915369820819002)) (.seq (.w4 240317428259824454 64248826008766498 249036839014041710 120125508863993726) (.w4 60870825673428306 142507270564684742 2323338939403510 302943519092186778))) (.seq (.seq (.w4 135715764585440066 128145587117826890 64249281294312546 221602031177238206) (.w4 142641106019620366 346149623031207450 134625107922034599 285067289633689150)) (.seq (.w4 315888915439878786 311531675687396626 64249281294312546 221602031177238206) (.w4 142641106019620366 346149623031207450 311557759040425206 135891736896802365)))) (.seq (.seq (.seq (.w4 22592475148914534 327710864461726366 60730186957785406 198657727570844582) (.w4 199077530339708246 116752310238908370 335311044242014342 317725069901499974)) (.seq (.w4 121105328432284038 249036839031213274 120125508863993726 142502782323854674) (.w4 122797111782085886 311522574668334146 14858037912308955 141937998406291066))) (.seq (.seq (.w4 198654630774515582 317302174411597422 135706843640169538 76354191396510274) (.w4 240319743541978426 70863243175856162 249036838993856290 120125508863993726)) (.seq (.w4 60870825673428306 142507270564684742 189089227300998390 239992674240763418) (.seq (.w4 126878730865810974 83256225195691594 60730144014272902 198657727570844582) (.w4 61294330943966550 2361706179397322 0 0))))))))
def a13 : List (Nat × Nat) := [(2137,2914932376555504377873),(2383,9445867916281265004561),(33,9297514839855736512529),(2382,557129540827259831635534905361),(97,2914932376554766065681),(2025,37221953942623635584093855381557968924),(2213,9408974428133845901329),(822,9298239920496060145681),(167,76166901784078624097697809),(16,856081162820263962584347427958715029372159690784010872173832928542724)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142507270617235521 2361070332876030 310821309353892777 135465839134450510) (.w4 76635237069561714 127864253870837354 302945610567323490 322228162606072478)) (.seq (.w4 107736508068464958 38354528343099502 240318768496967814 327714841636572258) (.w4 119984771375638398 142507270617239510 23612246394082558 196971819509947581))) (.seq (.seq (.w4 120409565202421210 135464069619845250 85782039744810722 61720988645000994) (.w4 262125403921385662 322220345809898362 142641106239038562 346149623031207450)) (.seq (.w4 285069845121931418 99469782852641602 117596434655940169 115478083553001538) (.w4 355723247030968230 346149915068143770 189089227301784822 196505889604179482)))) (.seq (.seq (.seq (.w4 136165949053409250 318138262935244538 118712773675909782 311529643979899550) (.w4 327710804623163526 62841906410756782 249036839027017506 120125508863993726)) (.seq (.w4 61152309244923218 346149927974020038 140916974140985298 330807389903594922) (.w4 124766603329739330 111541793398394102 119988709886199486 189085164445175766))) (.seq (.seq (.w4 221602031072120770 335489050535726422 13299944189927409 188945840000935362) (.w4 189089227302309846 336971111386519066 140948596770800890 248475628503639370)) (.seq (.w4 130393397094583878 142647277887497534 189089227332849618 141937319797921306) (.seq (.w4 120126209068568350 126568424716838510 271838781700119922 34981514451952846) (.w4 95633526684450818 96336642638810150 61012696997889718 61294331076347586)))))) (.seq (.seq (.seq (.seq (.w4 119988709954356938 122797111592423382 120126209068568026 3733106439165454) (.w4 31742379031469722 282673816128759115 61434875107812070 13581595093438374)) (.seq (.w4 130400797319302418 100840431412520034 61294837870298814 60026374955402954) (.w4 142502782323860422 141937319797921022 120126209068568266 140923661413983854))) (.seq (.seq (.w4 69315564629337514 19643129873376442 335451920449995402 240319262454779678) (.w4 60731411014289798 199077530339711910 124767406408011730 221602031077494006)) (.seq (.w4 335915763989155158 62419912982731237 265255413068890247 61441485071124377) (.w4 89865101043666446 77759083739678142 265220683844100574 141658250178790142)))) (.seq (.seq (.seq (.w4 314347164138677842 51581919529867106 77061512290698538 140948596970293958) (.w4 128563775385444354 198938506435959706 83247339082159350 107737671992936282)) (.seq (.w4 68617125574413082 60026374971132094 262125412511582898 327709107855756154) (.w4 60870825673434170 142501060132938694 116745554193616210 189089227302440326))) (.seq (.seq (.w4 355718067034068506 198661528397486234 77477892218461223 340096442140134086) (.w4 253546120913692086 22448310408515322 327715653641637162 60731449658115930)) (.seq (.w4 199077530339711910 124767406408011730 221602031077494006 335915763989155158) (.seq (.w4 319552050147692453 3739922504945222 134901038170312314 217795577546080902) (.w4 327715653461026122 60731449678177222 199077530339711910 355717809482698706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 346149915068143770 45114501072522486 40324788664995770 234407076604222966) (.w4 43708733394456498 140952458227295842 198795295114201234 240319172308964598)) (.seq (.w4 60731715990129458 142501060020870054 3733106232987042 120126209068568186) (.w4 189089227483850350 90293219118650906 256360063234149902 275779431358861002))) (.seq (.seq (.w4 357708520030766 40330582701182138 105068770671395398 288025074744499094) (.w4 136170673252540770 308436434492662150 14004542196352218 188945840000798630)) (.seq (.w4 240319094996804706 60731715990129458 142501060020870054 116745554189815202) (.w4 221602031066742890 275640433612623190 335880566732559614 335169835593934135)))) (.seq (.seq (.seq (.w4 249036839023480198 60449691209631406 61294331076347570 119988709954356938) (.w4 189085164445175766 221602031061503278 116752310247820630 248476190310638922)) (.seq (.w4 141371513596219130 322222141371131190 189085164445175766 120126209068568026) (.w4 335873578957739534 331085622235014455 335166472464174842 85781734760585902))) (.seq (.seq (.w4 119986308824107118 322220311449111198 189085164445175766 221602031061503278) (.w4 116752310247820630 119418187865040183 11195229736996602 196827388389556246)) (.seq (.w4 117729251953156670 249180024652109266 63412969788217078 83253558324039454) (.seq (.w4 60730543418706310 61294330943970214 142501060209215178 2607206326144418) (.w4 120126209068568134 189089227483850350 206851816280233498 339388476793103745)))))) (.seq (.seq (.seq (.seq (.w4 117729260635103806 73931535748514 36521496524955650 189085168811442250) (.w4 355717925446555162 198661528397486234 337805499124487702 308436563045056570)) (.seq (.w4 11197196767789466 61012697245616990 248616520838743746 249036839016274606) (.w4 74683171540306 36521496524955650 189085168811442250 355717925446555162))) (.seq (.seq (.w4 198661528397486234 137113840729789974 331648945808016186 75087773222634214) (.w4 213009897442714258 38069931085469354 280708267197539366 102394934505972834)) (.seq (.w4 249036838993857526 326301707201611654 322220337219701478 142502782323858094) (.w4 122797111571453182 120126209068568026 117589734518625806 117030455476981046)))) (.seq (.seq (.seq (.w4 34554744924866634 126594532588459942 77056117838516134 118016748545576210) (.w4 49750721480294858 8801842115977394 44831772736687366 915032077567006)) (.seq (.w4 141374872365105154 22448310436569090 118571452070822534 198795290835359478) (.w4 36527144397641238 118715818898163822 248623023227866586 249036839016274606))) (.seq (.seq (.w4 2607992321805650 221602031257456198 275640433612623190 252237106213885182) (.w4 339674242571504834 60731514279494278 96336642638814118 103379684629743286)) (.seq (.w4 327717075019957966 142502782323854674 116745554189817086 355714343389439306) (.seq (.w4 198661528397486234 141374314128638543 224970848902611403 119423582281074862) (.w4 196968795966476090 196546995659412954 256396334178435078 0))))))))
def a14 : List (Nat × Nat) := [(829,1134950541974577169),(2416,4685828821428348379165),(2383,42208100630134821786394924579696418862),(33,615301641447689131634689149476467249488017),(1884,792320013001820974314114228249),(1801,188590803777437953925643848505500973531731670692388904),(2386,628949709183249674643805052977),(2456,5172638419376069907514531257098305),(2381,623978302874734771397546483761),(1469,347129888734470856419886664959999634579502),(79,623978302948521747692384690225),(147,623978301657046999449167339567),(114,3310561561007076038832274231526443276361160493413769805896),(1821,159780935932490083156142147190769290303352923208795413235056209018077651549628590216384135001032310009117133236330508)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134900948013883509 23152032263374146 83256225378665534 249036838981667206) (.w4 60026374955404626 322220345809898362 118715818919399382 2607386707299802)) (.seq (.w4 13305768056921754 335170251981262458 355714635452582530 198661528397486234) (.w4 43708203932296522 20759271437436078 11192609614922106 275644621195513414))) (.seq (.seq (.w4 249036839023483566 60449691209631406 61294331076347570 119988709954356938) (.w4 189085164445175766 355717809417162146 346149915068143770 301811914531769590)) (.seq (.w4 8937257900516210 198795290750550890 122799533997366938 63409841951048762) (.w4 249036838993857174 120125508863993726 142502782323854674 65481027693778174)))) (.seq (.seq (.seq (.w4 126595245592610870 26389332471156186 195562670790607266 232432147575674462) (.w4 62425358962596326 305474783787417602 136164454160073338 130395617364744046)) (.seq (.w4 38079839443558786 327715653504799990 80855922652285246 95633217365935806) (.w4 98174356065420974 240319094751037126 189085164445175766 118715818898165074))) (.seq (.seq (.w4 335874257348922842 346147518570899326 71435033613838 30754794357982166) (.w4 246082051808338355 303500808220509906 261845599762842354 119421907418552782)) (.seq (.w4 271419365443571514 188802924851037934 73255883548599310 119986308824108210) (.seq (.w4 60026374971132094 322220337219701478 122656468593348566 351636593946463946) (.w4 221602031054032346 275640433612623190 12286856868467966 6826161406548754)))))) (.seq (.seq (.seq (.seq (.w4 49189197719339010 340233284243881998 128563775096168750 3730481900100434) (.w4 136174251081016442 23152010493497082 68473089509622846 188805411750088094)) (.seq (.w4 60168564135370394 60307858538432170 61152309244927258 124767406346281926) (.w4 327714575511784694 119986308824108130 189085164445175766 221602031258111854))) (.seq (.seq (.w4 68510035125669206 338549833063932185 201472807829314978 62424195235908930) (.w4 328555590149408922 3729816488583554 83247339129998606 249036838989137954)) (.seq (.w4 60026374971133266 116745554211972038 198797464176500750 30902334917514774) (.w4 189085168684179098 120126209068570138 225927953466725902 201475698470487818)))) (.seq (.seq (.seq (.w4 75930110721989850 221602031177238206 95634784908940814 142647277831653038) (.w4 189085164582147610 268147911231997678 266918978386986370 288020607835508694)) (.seq (.w4 199078947823886402 188805411740917774 285351254737131026 118290402492485406) (.w4 62424886592871842 327715653606903366 249036839003031870 61152309244923218))) (.seq (.seq (.w4 142502782323860422 355717981237482750 198661528397486234 57633708756868515) (.w4 188101397758673670 275642516535711290 141942568317162750 355718243274134778)) (.seq (.w4 198661528397486234 271385874305586706 28644264445675646 298156348636857126) (.seq (.w4 141934700070768378 124774033495885722 120126209068567890 142647278032459278) (.w4 189085164582147610 335908823245720994 41730003498901873 199077530451779226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198654630774515582 119989272471080914 47649399328312734 30901072351528322) (.w4 221602031250511378 346148205671028238 275635485599797202 301287525741040894)) (.seq (.w4 130536982067879001 124908826739937206 60731411043918946 198657727570844582) (.w4 61294330943966550 199077530528057034 68509742878238318 135889434605329409))) (.seq (.seq (.w4 60172876273093622 60307858538432170 61152309244927258 119989564657968070) (.w4 189085164445175766 198654630774515310 95351982794769191 120126209068574474)) (.seq (.w4 252244910306432526 266912617591278786 249036839023477542 60449691209631406) (.w4 61294331076347570 355724002949531338 142502782323854674 120126209059656958)))) (.seq (.seq (.seq (.w4 271134569316718094 188240185394007470 290556124573140890 342211992625677494) (.w4 188945840000931346 60731716188708506 198657727570844582 199077530339708246)) (.seq (.w4 56974062059982802 211748946525095473 199919339561877766 319829655332521350) (.w4 327713308327085386 221602031078152878 346148201449327958 189089227332848978))) (.seq (.seq (.w4 118715634217457178 54158998864724786 123641644016537041 23858961067904462) (.w4 188239300604140322 188802804572816166 249036839029646350 120125508863993726)) (.seq (.w4 142502782323854674 106998578168665342 124908826751863494 249036839023479438) (.seq (.w4 61152309244927258 119989564657968070 189085164445175766 198654630774515310) (.w4 248051728345369231 136308241180067594 105064504911826398 248051560566950550)))))) (.seq (.seq (.seq (.seq (.w4 204145724988528094 43142562198391438 339532899406122350 41457435990628226) (.w4 187955459037922874 70383886729714 45389238321741834 41730321015833874)) (.seq (.w4 198934091485224946 275635485790377210 114351526489557310 96336676999596922) (.w4 119707067229996726 28784439282306466 327714575403129394 355721601819282530))) (.seq (.seq (.w4 142502782323854674 120126209059656958 235991833819813390 114359120101049937) (.w4 221602031177238206 142641106019620366 346149623031207450 128706338159760615)) (.seq (.w4 188240202585673470 200059656374258978 10908420509345202 287738076305358858) (.seq (.w4 48344781141124606 198938506608842010 36531379235525878 60730844085427866) (.w4 198657727570844582 61294330943966550 199077530528057034 122799229011306094))))) (.seq (.seq (.seq (.w4 301249472255954166 30752075472381258 56058337495155622 287744256763299314) (.w4 53591564870164834 211748946525095473 240317673099034886 221602031130709974)) (.seq (.w4 189085164444781910 1449022219429486 494670712605958 42011435244393702) (.w4 211749994711815454 121673668319974962 198793336553939842 221602031250511094))) (.seq (.seq (.w4 346148205671028238 275635485599797202 116745494135117054 335879209364294958) (.w4 235988784141108070 190075609538569725 335873763345766962 117735428196702771)) (.seq (.w4 130538141702750342 83250036272598898 249036838993856546 60026374971133266) (.seq (.w4 190351801787818950 45669325718881630 47648816183975922 355714120122436850) (.w4 3740107025356954 293969562 0 0))))))))
def a15 : List (Nat × Nat) := [(2144,3579024177005775511583),(677,5172450256721412694358987666726942),(2156,21269351850579534172310377703378509838),(2118,5111627787012257202825165382623263),(1818,29246525157841969456288139898056327196),(2051,23204148639722426199300717919161057962864098639902),(2386,9297717502939285168177),(2140,4686035988111524634683),(201,5172450256418627625436998565208110),(1896,42372712503061510044004412862924832796),(404,694218402651048091698220093596148015808528),(1337,42372712347062022077331763548456714256),(380,5111484170553194841287160851038267),(1504,41873278325171771697156608218857177147),(1676,9297514839855736512561),(2242,104498378321611308061062552729730329817035877456726158318699069444)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198657040220889865 188946149238447762 114919633852929270 117727774533946994) (.w4 117451934725506642 249036839029646350 120125508863993726 142502782323854674)) (.seq (.w4 190351200681923838 10908531929191698 198941220893425674 300691470172361978) (.w4 4718783056020810 97329892550839846 105204539057838598 315044597970180698))) (.seq (.seq (.w4 279862996202884466 3870394939155210 240319172260465906 100841951675353406) (.w4 60731715977153526 60026374971136934 262125412511582898 322220345809898362)) (.seq (.w4 142641106239038562 346149623031207450 119703296304421018 235950022141349282) (.w4 48349127780142462 287739197249881426 198938506688007574 300691470170133754)))) (.seq (.seq (.seq (.w4 274336091763705162 116038104281055818 142641110380778802 199078947823879182) (.w4 48349119190735410 18508132919091554 47648420911448074 116079009699931466)) (.seq (.w4 125618724591182605 232854278366760694 205269133713806742 134619447333299238) (.w4 327709576188467898 249036838993861294 120125508863993726 322220311449111890))) (.seq (.seq (.w4 142507270617239510 201436795606471934 235103879202150626 232889321083702898) (.w4 255937386872245985 60730461833337306 198657727570844582 60168194813922646)) (.seq (.w4 199077530528057002 205306581559617134 331649461204094505 117727929180560194) (.seq (.w4 114916070103914618 127165823443996226 107740811665280546 103379684805510846) (.w4 327717075019957966 199077530339714942 221601739063627730 118715818971696470)))))) (.seq (.seq (.seq (.seq (.w4 107034366825633483 107740811661741030 262131172062989014 322220345809898362) (.w4 142641106239038562 346149623031207450 118718133885933722 135045430594803403)) (.seq (.w4 225538089415544446 189086890883089022 198654630774515582 205304524248131182) (.w4 134056566102757077 83253330456812650 355721601819281442 119982374762518682))) (.seq (.seq (.w4 322220311449111198 142507270617239510 331092265439565054 240312231455690262) (.w4 249036838993856902 120125508863993726 142502782323854674 124027882979136766)) (.seq (.w4 123641652468589386 188096797986851534 198802064184642822 83247339130004578) (.w4 249036838982977926 120125508863993726 346148201397161298 45107518268837166)))) (.seq (.seq (.seq (.w4 1338399856592026 275644616631189522 45810067677451518 124348720242525235) (.w4 240313021725216198 64248826008766498 355721601819281518 119982374762518682)) (.seq (.w4 322220337219701478 142507270617239510 242705901710447870 76490968928292594) (.w4 244960747681519307 138671114212544114 205269872470465266 234266114797176958))) (.seq (.seq (.w4 248616701046754874 83255207576278730 60731277894944802 60026374971136934) (.w4 60870825673434170 199077530451780550 198654630774515582 119989272471080914)) (.seq (.w4 141515047218616443 226696016988277446 126316192998171857 60731351025127106) (.seq (.w4 61012697245621158 142644778404873922 120126209068570138 346149623031207438) (.w4 280704714139077970 90709071605206482 248621292471258386 117446338318637858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1486116687386746 200059677619590454 116048304828648814 1760930159067662) (.w4 45670712983486478 47641102524686322 190353244940993886 188945840000929150)) (.seq (.w4 99997110321873934 98174356241450686 240319094751037126 221602031130709974) (.w4 189085164444781910 116745494061459054 18549364916292910 292250613983027185))) (.seq (.seq (.w4 198938506433987766 275635485663890770 335873763504362750 106335750857261582) (.w4 342064971676851914 269867598040467994 201471944645744866 124062933010683346)) (.seq (.w4 327711053533875626 73256403385918478 114352613147478878 221602031177238206) (.w4 60168194814055950 61152309244921514 142507270564684742 120971071864638710)))) (.seq (.seq (.seq (.w4 198940843007746442 275212160660872658 275635485663892726 116463933259060478) (.w4 198797528705081266 244848610467190310 139123128459925457 281162013407251142)) (.seq (.w4 139123128346941925 37826037038615779 160234434561642893 162345432464429402) (.w4 164597180740735274 165300816674754798 166848868887498942 168678426173051030))) (.seq (.seq (.w4 151227093582676354 84233953182551538 166283337662274942 32304176841986322) (.w4 163330843991937554 165864170354971202 169382710615151234 173323471961395942)) (.seq (.w4 185288529296167778 182753240175940742 178671719866242094 175293921358189506) (.seq (.w4 170930930366223186 167412381484651234 197530100910199422 175715691428385342) (.w4 178953156185232290 183316142881706998 204567589525984374 151647201496699383)))))) (.seq (.seq (.seq (.seq (.w4 153056693800210678 133740474596266214 119418591451874742 158827132694237686) (.w4 155027104540856710 101125256382583074 173604959823270618 177545734055465830)) (.seq (.w4 179796739303085002 181204749930533042 233840836789081566 261847661437982378) (.w4 283378972390918786 254248580045016790 153761313129169562 184719106894008050))) (.seq (.seq (.w4 166290128037942414 114352394068632590 167127633642326906 255518911030564250) (.w4 147849260699160738 145456650380316758 144189970034009038 142782547904368630)) (.seq (.w4 122801818876974566 174870063941750006 192319480839209390 44263174891307462) (.w4 40321301192576370 326303558538043386 240311118996900582 244815225481661278)))) (.seq (.seq (.seq (.w4 190919579417513198 71500718211598 275635485673725582 198942689914855058) (.w4 118719272116229370 322220311449111198 249036839000672290 189085164445175766)) (.seq (.w4 346147518570899326 55209905325804882 254245917120857526 134056690565979682) (.w4 83248589003494518 249036839018498082 326301698611415710 322220337219701478))) (.seq (.seq (.w4 221602031078152878 346148201449327958 120971071864638882 55808485325608498) (.w4 275212160660872658 275635485663892726 116463933259060478 198797528705081266)) (.seq (.w4 244813426095101478 138841030765354807 196541472427939446 135466650854032006) (.seq (.w4 271415156244811562 342066427626199526 327715653458399074 80855922668149422) (.w4 221602031177238206 95634784908940814 61294330888128174 184335278622836426))))))))
def a16 : List (Nat × Nat) := [(2242,345756130343186513680259008322234713505807),(1654,2771072243144267310186924149459742197381619357478535020572),(691,239584376892486252886187255782151637155868),(2091,2920904691292509331262735229517836),(2212,43847524796681323369844468849047518737224935112720),(1458,1617782763539337744717980989583106235989978163423911265886627082747948),(1610,43847558255969222218387107258633541192555229347912),(131,9297649948944874610737),(2146,76165278470600137657163805),(1739,5111523784029509385252331804172337),(824,338265654680764750276902358170386742156867261337911340),(268,615301641447689131634689149476467316596876),(1088,58445928166365614915622),(1997,41875245798136021932173615302227533873),(1309,47249532503352218189741678074827707210730496357318057082263567113745881187398232844582916)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142507270617240693 235950022146987262 198938506688004622 188807739437286962) (.w4 140778298373641466 221602031066621434 275644934600985942 141058123955508478)) (.seq (.w4 221602031066883578 275644934600985942 130082219066463486 355718148740031926) (.w4 346149915068143770 261883356864519834 136448948728303097 221031771164318470))) (.seq (.seq (.w4 106331147766275422 60167297229851834 122797111759799978 82121391761981606) (.w4 355721601819281726 119982374762518682 189085164445175766 269866640293045870)) (.seq (.w4 246927571982027290 224130044639251610 196546050924025270 92963650256046226) (.w4 327712865899447346 73256403385918478 111537644299684230 355721601819282610)))) (.seq (.seq (.seq (.w4 95634789277046938 61294330888128174 346148205859374794 302096710389665746) (.w4 268603567718862230 188807739437286430 189089227332850938 285489549325964826)) (.seq (.w4 199501456562790754 281130604102624586 256502003489348459 342066410446325682) (.w4 246928044465393390 75930110721990454 221602031177238206 142501060020999694))) (.seq (.seq (.w4 275362115334252142 71500718216726 36527144397643406 119984784230260378) (.w4 190919579417513198 18517229843977746 114916068997962542 22732976401884666)) (.seq (.w4 269867597931154054 214278824132942958 281127060856442402 285494192182336302) (.seq (.w4 36528712187323490 111537077381701274 355721601819282610 119982374762518682) (.w4 322220345809898362 142507270617239510 18514180341961982 122377334522449262)))))) (.seq (.seq (.seq (.seq (.w4 300691714992578194 275212160660870450 244858295481603318 271841332910689765) (.w4 269444324608904770 119698288371639502 60168615698042274 60870825673426602)) (.seq (.w4 262125412511582898 322220345809898362 142641106239038562 346149623031207450) (.w4 281164379820071066 92963650355140189 73256403423921902 221602031177238206))) (.seq (.seq (.w4 95634784908940814 142647277831653038 189085164582147610 123786886788455927) (.w4 124625882970391270 119144400939584938 95634870807888854 98166229987429414)) (.seq (.w4 60449691210417862 61294331076347570 355724002949531338 142502782323854674) (.w4 120126209059656958 331657745289418254 132646987665054938 269868036014673762)))) (.seq (.seq (.seq (.w4 355721601819281442 119982374762518682 322220311449110386 142507270617239510) (.w4 34554689331991806 275748147963170122 119701324931864714 133914552953243507)) (.seq (.w4 221029022435315418 269902971195297082 248898223220791593 188946149315124726) (.w4 326307466753018718 331507757277977262 34976918758165818 60168615698042274))) (.seq (.seq (.w4 60870825673426602 262125412511582898 322220345809898362 142641106239038562) (.w4 346149623031207450 281164379820071066 281126889190002133 119144400939190130)) (.seq (.w4 117586517276558294 54958034341137670 244816548400661674 492591948432622) (.seq (.w4 34979134966793338 300694433535820338 275220561760157698 188945840000931346) (.w4 109426315883250702 60449691209631406 60870825673426610 61152309244927258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119989564657968070 189085164445175766 198654630774515310 118715634217454922) (.w4 120964436249355594 199504609077171766 34558494658825255 119703309262591930)) (.seq (.w4 268883057289563554 159247227674234354 163753013506281926 166004912138424902) (.w4 169523452398604934 172478639009501930 174448908013998470 176419172723528018))) (.seq (.seq (.w4 178107962455822626 179656027584401642 150382582763819198 196966674230612746) (.w4 196544448881563038 184019233343083522 183735679648598170 153759809992724186)) (.seq (.w4 135041711148305954 188805411793866454 104359465552911978 96336676999596922) (.w4 167135600805742262 249036839013258650 198657727570846818 120123108093267926)))) (.seq (.seq (.seq (.w4 147849260816991246 145456650380316758 144189970034009038 142782547904368630) (.w4 189085164392879590 18514180340127258 214281289330495763 218923169831487775)) (.seq (.w4 127163645914586222 83256225251659338 355721601819281798 119982374762518682) (.w4 322220345809898362 142507270617239510 317859389709456638 327709747952684458))) (.seq (.seq (.w4 104358808347937086 221602031177238206 142641106019620366 346149623031207450) (.w4 286613800060361739 252557324946968250 121809011493638418 355721601819281726)) (.seq (.w4 119982374762518682 189085164445175766 235950022141355630 33013190985977154) (.seq (.w4 62419440532620203 127863794313536634 141097146895606907 214273979402750106) (.w4 73256403467306734 355721601819281798 119982374762518682 103373517056576158)))))) (.seq (.seq (.seq (.seq (.w4 142647277832701646 189085164582147610 128285109221754895 153794818267224742) (.w4 153757920379866553 240319172308968570 70863943237699902 249036839029638946)) (.seq (.w4 120125508863993726 142502782323854674 236618951700190462 134056561625074306) (.w4 33006989150457598 204708335604536446 55107117137073306 12321052250145598))) (.seq (.seq (.w4 114359120101711862 95638921082504894 116751579974272686 302096710498848046) (.w4 240314597902716266 12745884548268066 5841836275205098 6545515126784222)) (.seq (.w4 17666164746027014 494022214489322 198797464268768382 355724002683459122) (.seq (.w4 142641106092759194 300689309758465646 117586736410985634 199078947823887702) (.w4 6585583062426954 132367690248824017 134619520064887678 134478503607868290))))) (.seq (.seq (.seq (.w4 60731350939798966 61012697245621158 116749080547493570 42013827616148782) (.w4 17663785297053242 40462042978518326 199923669025890298 221602031250506766)) (.seq (.w4 346148205671028238 18510319167672274 275644620922233186 252525801030620414) (.w4 119986991786429002 198654630774515582 346149927974020038 252521067967352786))) (.seq (.seq (.w4 355718170202671698 346149915068143770 124069796283980811 85782039930932650) (.w4 355721601819281186 119982374762518682 189085164445175766 92683342452598382)) (.seq (.w4 92961342761570038 221602031068843582 132690830804061526 23440550900206153) (.seq (.w4 118715634217455290 120832353013013042 299560965882578090 118291089471112762) (.w4 235241974 0 0 0))))))))
def a17 : List (Nat × Nat) := [(1309,23021148724622785120784306439877263701178176774193),(925,614085965161181178805388681281),(1302,628941245632610248452584611905),(1860,594278925123059519155365060673),(777,76166864962649171033595953),(583,44945948050442257730884099513937479362420782759980),(1555,254559957953569349181004690126740983709724),(2334,2525859469868771908498834349095164764053752806372991533072),(515,31074274533937360504405841771162607662),(1092,46588107983786590981019691304197621424760212013084),(46,41872608926417923338269672860339666975),(1760,2810128035870415856041458777093834080268984344),(957,29246525120680191383053827719167180816),(658,12656108425973419598594083170182047058225548966850202941227024),(942,12053396352622338852064021609687865131942711789618469749882896),(1794,535782613745329646223979119238397651995674377019787196765008933295713264489154843021827989515)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 494022405981493 198797464268768382 355724002683459122 142641106092759194) (.w4 109427063083574894 117587445258715662 117727323504712578 199078947823887702)) (.seq (.w4 252594712707540298 355717912453386081 346149915068143770 132366569272938163) (.w4 33432714899823626 60731350923673986 61012697245621158 116749080547493570))) (.seq (.seq (.w4 302096710498848046 17671696665611626 40462042978518326 199923669025890298) (.w4 221602031250506766 346148205671028238 18510319167672274 275644633807135074)) (.seq (.w4 199505639868536062 247630438158669366 97042546249505850 249036839018498894) (.w4 60870825673434170 120967618824184774 56085111027862890 117589781478440970)))) (.seq (.seq (.seq (.w4 132371315123094422 47218859731259126 300686208693376562 200066751703747830) (.w4 288020504722743618 327713308452521122 119984771375638398 142507270617239510)) (.seq (.w4 42013479723013374 235952487625205066 247634290632658222 153763598150206106) (.w4 127867333332503742 132647447215541834 83256135124717234 60731715981609350))) (.seq (.seq (.w4 61152309244926886 60870825673434170 118715634326905798 120832353013013042) (.w4 353555544343722 46936491495064698 288020504722736446 36527479414396150)) (.seq (.w4 198657727570846818 142507270564678994 300686208761269590 189089227612030114) (.seq (.w4 200064428126049818 252553622599699782 225533429266681531 23440550862064898) (.w4 236652451174357890 135041389029297902 11761787390987990 6547941813322654)))))) (.seq (.seq (.seq (.seq (.w4 114359120238943242 116745494181643966 334041710940458350 1202073485121078) (.w4 40321301203460418 17663776706855134 40462042978518326 199923669025890298)) (.seq (.w4 221602031250506766 346148205671028238 18510319167672274 275644620922233186) (.w4 331049996613653758 134056342576760754 75930492974075606 221602031177238206))) (.seq (.seq (.w4 142641106019620366 346149623031207450 244960747756879907 4723414032227339) (.w4 196546050916031498 240319262256208334 70863943237699902 221602031177238206)) (.seq (.w4 95634784908940814 61294330888128174 199077530528057034 252594377647007342) (.w4 234260433497037737 127863918962085398 7819913528941578 299561176446075382)))) (.seq (.seq (.seq (.w4 288020504722736446 190207997598835042 327713003519151466 60730543616885774) (.w4 198657727570844582 199077530339708246 116752310238908370 18514180544204078)) (.seq (.w4 109429485593761330 94507158545408323 128148808332417538 249036838993858098) (.w4 120125508863993726 142502782323854674 55767469527602430 43848723744227330))) (.seq (.seq (.w4 4722988812410834 275635485736503422 249036838991366462 120125508863993726) (.w4 60026374971133266 346149927974020038 118715818962784210 199923707724506442)) (.seq (.w4 118439738474701194 234265131307075310 119986854349314866 198654630774515582) (.seq (.w4 346149927974020038 235949962079178706 129381082835657098 7819076135354502) (.w4 249036838991366462 120125508863993726 60026374971133266 346149927974020038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118434709058293714 118719272126194058 47218858889678070 40463155331536094) (.w4 43136042596631582 188805407556837942 198657727570846818 142507270564678994)) (.seq (.w4 189089227332848982 199923690511210010 36949326665782839 501757441672510) (.w4 355724002962113762 142641106092759194 36525044115514990 199501465151020698))) (.seq (.seq (.w4 234264955005802034 205269537453837886 230883609008251538 223426911200939434) (.w4 288022824115832030 55803648970393126 296744996345152542 266912265461367430)) (.seq (.w4 188945840000797990 83254636089648226 60730693779392546 60026374971136934) (.w4 60870825673434170 199077530451780550 198654630774515582 119989272471080914)))) (.seq (.seq (.seq (.w4 235950022141349282 200064428094590318 18510319334786274 43848516448134474) (.w4 123497161255355518 198792395959902450 327715653504799990 60731350882257214)) (.seq (.w4 60026374971136934 60870825673434170 199077530451780550 198654630774515582) (.w4 119989272471080914 123463300728425774 120126209068564514 55352425362953742))) (.seq (.seq (.w4 242701882448093286 200059682122958046 199504608992895298 199078947823881554) (.w4 335873638873632162 55348357723789874 292109438413905842 275635485599667730)) (.seq (.w4 188946149238707454 139121122818957415 47228008122093182 41737454985609230) (.seq (.w4 188245171743170662 340937465608478894 198800921675235406 327713007804814870) (.w4 85787910880041646 355721601819281518 119982374762518682 189085164445175766)))))) (.seq (.seq (.seq (.seq (.w4 118715634217461358 285521744508822858 9791720237767437 40321305446514742) (.w4 9822201779651710 47219117413303869 172726468321543678 172056864631362974)) (.seq (.w4 169242020374450958 165723475788108466 163190132306285138 158404907343876594) (.w4 155590574185058686 153901797337404250 152213007604978586 150524200692945862))) (.seq (.seq (.w4 149257619131012082 147993313901745210 146724477482112126 145598599049057430) (.w4 32872041344340498 145175643591742286 93951265184094198 206956046459801618)) (.seq (.w4 55243868779123750 275775695016765054 40885827521548286 46655918403551542) (.w4 248622670946042430 492591946727430 40322512369421578 174875118941176958)))) (.seq (.seq (.seq (.w4 198938506448017210 273951287253082102 99996856964551286 142782547904368630) (.w4 194574678058014182 262131983789263550 326301732972202874 322220337219701478)) (.seq (.w4 235950146698156718 60731411172491790 221602031250512806 346149927974016526) (.w4 119982374753603538 189649862450807870 335870916021523734 154041850870989450))) (.seq (.seq (.w4 155730658836680938 158262018073497802 158686377961787778 159530815840522650) (.w4 163471534234210778 165864170354971202 168538006512145026 170226800539406742)) (.seq (.w4 171915590271701350 174308076035969326 176278349335302394 177967147657924814) (.seq (.w4 179515221376438438 181907720025346174 184018743698591834 185003871758651450) (.w4 185707546316317642 134844434 0 0))))))))
def a18 : List (Nat × Nat) := [(940,304922247286284033540224724186462593335324),(8,29246504840746467809954164321714159644),(1794,164639622876209422410009044368186890503306366259789840),(55,239584709199445585033898349565118995726352),(1421,36876222431867507923607629),(1458,13252876398914254804729700266664806282903123285734254098385558401792049168),(1724,29246504677337777460343841623499833360),(777,9297586898550091423793),(2073,41873278325171771623320092328117895180),(2028,41874170679385347057900523245011320862),(69,1538897074507214588899677816605430634762059787),(1486,23021260149395292326902712190410952650980222935082),(1242,343033206428670882819746593255349276745758),(1028,44592247026185782878386979324036327693644844772795733556972666673026083962044604137510)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144331218679173137 93947949438409198 175996625109979666 118861800622988062) (.w4 324329853330588610 244398291618831258 198938506540948866 166289702821502966)) (.seq (.w4 99996856748155918 142782547904368630 194574678058014182 326308278479293118) (.w4 322220337219701478 183739991672036014 249036839020337994 198657727570846818))) (.seq (.seq (.w4 142507270617239510 74030315672830 41025190466618634 52144019015008274) (.w4 56085574926925838 122794023420755978 69323315875652938 128708592898346866)) (.seq (.w4 118290638674534574 191197416483782698 345167338222067346 56085308611044646) (.w4 351845868568626 182608284900197646 22875178634649586 188805411750085446)))) (.seq (.seq (.seq (.w4 275635485711734010 249036838993856902 61152309244927258 119989564657968070) (.w4 189085164445175766 198654630774515310 335873638873632162 189649862300473906)) (.seq (.w4 330773619843601686 129271461251188878 174870420352863982 221602031211185214) (.w4 142648008105200982 235949962088486142 341367997379157939 189089227564713018))) (.seq (.seq (.w4 335873638873634330 105068327467588146 100704971304307398 251858515662708450) (.w4 120125517282870550 189089227332850938 121676643847345690 122372893508837362)) (.seq (.w4 493816325021690 94651297541200886 198938506744762110 324761755387237622) (.w4 114352394107290638 221602031177238206 103375346768483854 60449691210680014))))) (.seq (.seq (.seq (.seq (.w4 346148205859374770 189089227302309842 40189341526103578 57640782542349838) (.w4 135038588857294866 38216320624957866 134478748218756442 198938506556411318)) (.seq (.w4 107741881168631030 221602031177238206 142641106019620366 342066213128966098) (.w4 25585113915924122 284819006064633369 55810830169212449 74695937819186))) (.seq (.seq (.w4 245945815670918354 240315027472323854 61152309244922870 60731411172500422) (.w4 221602031250512806 142507270564681230 275634454807514454 107143468753425662)) (.seq (.w4 37510253883755218 262126859893283242 322220345809898362 249036839020337994) (.w4 198657727570846818 119982374710224494 2753432666702894 142645856326713450)))) (.seq (.seq (.seq (.w4 334434512447280382 40322860224677434 41729131569553054 130261451386191886) (.w4 122374744487830854 105067778625444954 141093560689822338 324757520549353898)) (.seq (.w4 114352497180089006 322220345809898362 340947004568306190 284783207516671394) (.w4 17671606432368230 104364348799647822 355724002881373886 142507270616848538))) (.seq (.seq (.w4 118719272052133206 275640437588692214 285492070536122326 136276128970378278) (.w4 284789362285937446 17671606432368230 340936649611214954 104364349041738454)) (.seq (.w4 355724002881373886 346148205744298138 109427058767761362 335873578745928242) (.seq (.w4 275635485673065890 233947945761576190 268882620206352834 173882410268694786) (.w4 170790184287802198 167271639701197534 176138019868709498 177827840393548366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179374900499780154 181908102277566962 184019100180877746 185004211061068158) (.w4 185707838374089030 92822053807919594 244117078613102842 151364738710311142)) (.seq (.w4 204988749684085942 128709666658651346 176981697485410162 180217963776381990) (.w4 277185693984953822 298018514598956438 282678106573309474 46523985774976090))) (.seq (.seq (.w4 5982595239313638 260575513429214362 633320845544794 45818966946545674) (.w4 9078961758602506 287743367948469410 287884603582390626 92399235785102582)) (.seq (.w4 60307858538433526 262126525033026190 326301732972202874 322220337219701478) (.w4 148412232128076462 146019617514131562 144612195549253670 143064035766243330)))) (.seq (.seq (.seq (.w4 273949882806636506 342062579281499238 198795449978388558 22870741910094862) (.w4 104364349041738454 355724002881373886 199077530412980378 120125216732554862)) (.seq (.w4 335877216574573906 126423057177447726 227924725567914162 137995291352302310) (.w4 137010777526700594 114774529294140854 283382073445654214 77479597391415938))) (.seq (.seq (.w4 1479429679943062 56085154290142782 120268135943438386 292109906293882894) (.w4 41728942365279510 198941616255869462 92396182189839610 249036839029640030)) (.seq (.w4 326301707201612466 322220337219701478 119983057610152622 109423962095029578) (.seq (.w4 29484587565780238 235950632026705362 22873903067893662 346147518570899326) (.w4 122803708847003150 189089227332851218 114779909704226330 55241034103984046)))))) (.seq (.seq (.seq (.seq (.w4 19775320325301542 189653143619961262 114356543247815930 221602031177238206) (.w4 96338472350717454 142647277831915190 275634454828492398 332185036210902270)) (.seq (.w4 334464211018517694 352309777079966 288029515601215502 320671511865267538) (.w4 141514433192992870 212255189966750 140667817559793902 29490111019421462))) (.seq (.seq (.w4 342063244986754522 188805407535857770 122801870317491450 235956649277721846) (.w4 104364348877767182 355724002881373886 199077530412980378 120125216732554862)) (.seq (.w4 282960512748719442 282995603529731266 69314783047651033 14710952382500338) (.w4 129270937249448886 304354033671937194 134475832230741162 40885608366284650)))) (.seq (.seq (.seq (.w4 134619498683237406 306597312040075266 188808053080260718 73262274416417454) (.w4 60731449695472630 96336642638814118 103379684629743286 327717075019957966)) (.seq (.w4 199077530339714942 221601739063627730 116745494134721878 18514180544204078) (.w4 90433956550904870 355717882437635626 346149915068143770 199078947700019154))) (.seq (.seq (.w4 127157474099367455 249036838991366462 120125508863993726 60026374971133266) (.w4 346149927974020038 285489618109796306 123076086880965751 334745801875723382)) (.seq (.w4 116463864385307042 304354033671937194 188803036483486890 73256403196123822) (.seq (.w4 221602031177238206 95634784908940814 142647277831653038 116745494082430574) (.w4 109423962204212526 189089227302444978 40885372112016922 283477242))))))))
def a19 : List (Nat × Nat) := [(1242,45312037396683606452182187779777444859418080723089),(2013,694251467380108752749609708354136765227142),(1789,19406483723982689902606),(2010,122138163847213085303741793383095089956461601959451829413743638974312475574384),(2028,9297933675721398951985),(903,29246261479085852204083632369886789656),(2162,85742913667736023747775448060214517807)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 306596620581544393 66787777897145674 222583748872964246 205554998281442898) (.w4 13590149717657762 221029911274657054 188805407317894070 18514180345761098)) (.seq (.w4 53411124551418462 22730524177532466 123082829979386686 225541113071996338) (.w4 22456985978994714 326303489822625066 240311118996900582 119988709750545690))) (.seq (.seq (.w4 78462990207879858 68611928664377038 322220311449110234 189085164445175766) (.w4 346147518570899326 68654959993493006 355720077156885729 346149915068143770)) (.seq (.w4 94789767382469843 122379649343229406 29632884513636586 115478912452984906) (.w4 198938506547105230 324760166249338102 355721601819282610 119982374762518682)))) (.seq (.seq (.seq (.w4 189085164445175766 235949962017449582 306596620581536270 259416470564709706) (.w4 342486363811546550 221602030972896438 275644934600985942 18510727263098110)) (.seq (.w4 55803099200036786 133394204813754370 128706337991101665 298998483248450854) (.w4 275634489167389990 72071884117246 198938506688012810 299033501124728058))) (.seq (.seq (.w4 343197421340657261 198938506688005514 327715653504799990 119984771375638398) (.w4 142507270617239510 259423432535119102 83253923198078670 249036839023478818)) (.seq (.w4 96336642638809758 103379684629743286 327717075019957966 199077530339714942) (.seq (.w4 221601739063627730 235950022217633110 21330785445552050 68619775529913382) (.w4 222016173249171151 224131195579467938 37794163978737078 128143388052101658)))))) (.seq (.seq (.seq (.seq (.w4 224163248904412254 119138138639107029 77763735189259986 264939891749359410) (.w4 250451914868983330 2611883456922806 133352998735780066 73256403418809358)) (.seq (.w4 88596652185814718 78462981617683102 61152309244927258 119989564657968070) (.w4 189085164445175766 198654630774515310 235950022146985290 21325348261659150))) (.seq (.seq (.w4 55803545889342078 304355068793389058 114640821482915742 355720077180735394) (.w4 346149915068143770 115478616168370083 68610210751650818 60172876273093622)) (.seq (.w4 60307858538432170 61152309244927258 119989564657968070 189085164445175766) (.w4 198654630774515310 296754282085158190 335870580850098782 199076680133805983)))) (.seq (.seq (.seq (.w4 198654630774515582 77057744604997230 248616443236911950 2611883456928718) (.w4 140668251446775050 62419440500252155 8236211944072419 2604547858439674)) (.seq (.w4 114775732062850622 141515343569031070 79656887322526 36530734834320006) (.w4 102388758386515610 95638723338636058 98174356065420974 240319094751037126))) (.seq (.seq (.w4 221602031130709974 189085164444781910 116745494061459054 18514180544204078) (.w4 130077275639581734 199078947823887854 120126209068568126 217756773753759342)) (.seq (.w4 332211535100847882 327711040663129878 105626102861465918 221602031177238206) (.seq (.w4 95634784908940814 142647277831653038 189085164582147610 41729556774822347) (.w4 258613924611954766 259449574903579774 79587163794775030 198795604503232734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83256225450235126 249036839003031586 120125508863993726 60026374971133266) (.w4 322220345809898362 142507270617239510 18517229772543230 134756860325071910)) (.seq (.w4 285489609379357066 116745369615401566 288020543428395675 251849750481929790) (.w4 129834569996502454 188805407597464766 198654630774515582 199078947823887982))) (.seq (.seq (.w4 275634485073710955 295594174001779966 252561856132095430 63409842810457414) (.w4 49338752613817450 286616132150435474 271419365327703850 23434696701322466)) (.seq (.w4 198792868666871542 36527144397641238 75930110575713946 221602031177238206) (.w4 95634784908940814 142647277831653038 189085164582147610 335873638873632162)))) (.seq (.seq (.seq (.w4 118433935805323826 23471672022474674 62420724979273265 77060404215618474) (.w4 75929896006520426 114916404907675402 103379684689124354 96344811667523278)) (.seq (.w4 60026374938232502 249036839023485894 189085164445175766 21322444881333586) (.w4 116745369708470194 198654630774515582 232403230743144046 65379111311444310))) (.seq (.seq (.w4 246224137913567386 139129459151676866 135467531361258690 66219528968146374) (.w4 249036839023479602 60449691209631406 61294331076347570 355724002949531338)) (.seq (.w4 142502782323854674 120126209059656958 23442079790732814 335877216738542174) (.seq (.w4 287994538532474158 287737801704146038 199646600778810982 198938506461128022) (.w4 240317673236141302 221602031130709974 189085164444781910 343227297197270638)))))) (.seq (.seq (.seq (.seq (.w4 124906735289179341 83254636165146138 355721601819281442 119982374762518682) (.w4 322220311449111198 142507270617239510 330778743586493694 136308069377181838)) (.seq (.w4 198654630774515582 199078947700024942 294774938065077367 223849067692228610) (.w4 240317673099698570 221602031130709974 189085164444781910 18510727189440110))) (.seq (.seq (.w4 335876082857741350 223883921475835414 223847087969730781 73256403481330806) (.w4 221602031177238206 95634784908940814 142647277831653038 189085164582147610)) (.seq (.w4 304348514498055206 235955111588725402 342488240698631498 317863892023158287) (.seq (.w4 252275721058717430 304355270690540738 324760166186156698 107736508068464958) (.w4 60172876273093810 60307858538432170 61152309244927258 119989564657968070))))) (.seq (.seq (.seq (.w4 189085164445175766 198654630774515310 235956649277721846 23468627136679206) (.w4 138560096770139629 119982297586670654 198654630774515582 199078947823887982)) (.seq (.w4 245097542364733899 38211390008135442 355721601819281798 119982374762518682) (.w4 189085164445175766 55944523108558446 117730463388737534 42012569166879926))) (.seq (.seq (.w4 188803251419942422 85782039930936986 221602031177238206 103375346768483854) (.w4 142647277832701646 189085164582147610 256077857179018758 62417220166553182)) (.seq (.w4 327717693719650302 60730844076116286 60168194813926310 61152309244921514) (.seq (.w4 142502782323860422 206957815980823806 335878728322982346 221602031054032174) (.w4 21328930320878934 302066629516137998 52134970 0))))))))
def a20 : List (Nat × Nat) := [(820,1121528813466542157),(1843,338265654680764753766207036170163694506096652278251548),(2124,41873278330128670305553836355195732015),(2108,2576175537318048962217576929673263),(1000,72846045340645959844618317),(815,1148554809277276237),(2360,615301641447741126325744619949804743794833),(151,9297514839855736430639),(161,594258977182804472332735324225),(2389,4686035988661414764575),(2438,628911927963855344353289969695),(285,42207877484015098626691486349638483984),(1590,76167012464543066355015709),(166,9298172366501649588273),(2162,2497923049768853434498033471652304352671162384),(2433,42373686088437277507334986136266588190),(2047,631425589261915010785778081841),(397,76165905659898643781918749)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 355717796473802485 346149915068143770 118437797074242806 55979051125252018) (.w4 95358867579276849 138560191312757818 355717745165541374 346149915068143770)) (.seq (.w4 235956649277721846 55943866753163186 56226188091892171 119424664535766230) (.w4 127861913060055526 42018543693532778 138560302896457210 188945840000931346))) (.seq (.seq (.w4 73256403418809358 221602031177238206 95634784908940814 142647277831653038) (.w4 189085164582147610 235956649277722018 23441504254231054 291785560310482486)) (.seq (.w4 196965669230284098 94511221593282010 4722031000755754 85781734760588386) (.w4 355721601819281146 119982374762518682 103373517056576158 142647277832701646)))) (.seq (.seq (.seq (.w4 189085164582147610 301955839840263723 79593588862293458 126878795032894358) (.w4 275644809901055530 85782039849542754 221602031177238206 103375346768483854)) (.seq (.w4 142647277832701646 189085164582147610 18517229768740258 55943802574670886) (.w4 4722184488977838 18511019254818134 249036838991366462 120125508863993726))) (.seq (.seq (.w4 60026374971133266 346149927974020038 335873638941003730 23433442764593714) (.w4 245059717508302390 132367518685528198 73256403179340858 221602031177238206)) (.seq (.w4 95634784908940814 142647277831653038 189085164582147610 109430598021745966) (.seq (.w4 55943866753163186 141055710046134730 51167296372933690 221602030967136714) (.w4 23478539840326998 221602031263488817 275644934600985942 304383587276100862)))))) (.seq (.seq (.seq (.seq (.w4 136868154547703629 122372816266926782 344175213656867066 306596620581542862) (.w4 80856507011370282 142641106139678398 2604358760992722 199782940127731354)) (.seq (.w4 140949498855232782 120126209068565562 344212352452204046 342487884186852441) (.w4 327710134616395538 249036839020334070 322220345809898362 189085164445175766))) (.seq (.seq (.w4 119982271735205210 141093633769409806 221602031076315042 38220791745547606) (.w4 319827575769367610 221602031250511378 346148205671028238 275635485599797202)) (.seq (.w4 199639874776405246 289294902368638226 87056240458403078 299003620987831858) (.w4 342488906628538002 140674882792137162 188805411750088614 85786833065940218)))) (.seq (.seq (.seq (.w4 355721601819281518 119982374762518682 189085164445175766 38213790878213742) (.w4 189644927533258282 8805186862290194 55802416318849210 198938506688010454)) (.seq (.w4 189089227474801910 189649858084279834 188387488973034770 40041076284268538) (.w4 55804134267355154 141764663246002390 101826641711008978 191199989209697554))) (.seq (.seq (.w4 61012697245616990 275634450700895938 100001319242505114 221602031177238206) (.w4 142641106019620366 346149623031207450 188807739437285678 87894780387628282)) (.seq (.w4 31036264884935358 40189106400726314 92404162121895870 355721601819281658) (.seq (.w4 119982374762518682 23436354808909778 34977000441452074 275212160678299170) (.w4 21885167027557626 492639192681734 2609405501441150 294780504353346906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120261349918704458 199782652365576406 275635485602289190 198797777709240278) (.w4 279827147329834194 324757589181271234 355721601819282610 119982374762518682)) (.seq (.w4 322220320039307954 122381749600200302 199782652365576406 275635485602289190) (.w4 198797777709240278 77056843723478331 102392357607509942 60870825673434170))) (.seq (.seq (.w4 117453021200982982 249036839016274606 120125508863993726 142502782323854674) (.w4 38213898460402942 191236058432341050 117735449663046609 341644236871503042)) (.seq (.w4 71436221612678 294781496324726414 188945840000795466 102394934505972750) (.w4 96342410780413106 98174356065683126 240319094751037126 221602031130709974)))) (.seq (.seq (.seq (.w4 189085164444781910 122797111571457646 38213898247406234 189644927533520422) (.w4 216354492836943122 16121544226577226 104360135508298946 60026375114000062)) (.seq (.w4 262125412511582898 322220345809898362 199077530339714146 355718316288839634) (.w4 198661528397486234 313071507264149975 87048805996760826 199078947823882198))) (.seq (.seq (.w4 221602031061500570 116752310247820630 71436304422799 253547383542055674) (.w4 277188958216856894 340096119969614670 115479432296861634 198797489886531506)) (.seq (.w4 327713007804814870 104360135508296718 96336676999596922 98174356065683126) (.seq (.w4 122803291974338246 275634450422631670 100001319242505114 221602031177238206) (.w4 142641106019620366 346149623031207450 199782957167086938 141904361496970298)))))) (.seq (.seq (.seq (.seq (.w4 124768024923939110 100001319242505114 221602031177238206 142641106019620366) (.w4 346149623031207450 77064201028542759 139122793382093970 298575485910984198)) (.seq (.w4 199778026829583630 102394934583952446 98174356241450686 240319094751037126) (.w4 221602031130709974 189085164444781910 117448996819641966 101263696015562287))) (.seq (.seq (.w4 141231725481331519 114774512073117542 326307466753018718 322220337219701478) (.w4 355720077182180014 142502769417984154 100736519072322814 138560354451134633)) (.seq (.w4 120126209068568478 123190991421642254 101263696011271978 60731204880508470) (.w4 61012697245621158 142644778404873922 120126209068570138 346149623031207438)))) (.seq (.seq (.seq (.w4 280704718440467794 222582914823196078 122378545612004194 141232962318703282) (.w4 101271126304555654 102396433720741054 96338300538521710 98174356065683126)) (.seq (.w4 97611281558734534 298020150769680794 56084222217749658 287745253195710474) (.w4 188799609240098326 29634146957861218 36521457870251486 199778159674859162))) (.seq (.seq (.w4 100001319242505114 221602031177238206 142641106019620366 346149623031207450) (.w4 287564852829949174 95351265641431922 122237004822545138 304348922540788150)) (.seq (.w4 119981687513750590 120126209068573710 341080865815996014 307020306190238734) (.seq (.w4 45387842191825698 266487832213128650 264801177119301910 45950809313580878) (.w4 352176840835482 188946149321278738 47648816014101770 41061457187905638))))))))
def a21 : List (Nat × Nat) := [(1930,1544895451284027820737499511708822528928302271753441624092),(166,1134950541974577201),(2433,623959561720422982357938044987),(1653,42374254090003829942754237849354756173),(1507,41875570366208491926127445151834447901),(1419,9297523848155308236829),(719,1188499515036991240361582264416),(291,1563334032163868630236856527047955537999477079529947750404)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2607391079597197 198797777709244058 106996928763860214 97041167638011590) (.w4 141093650782162686 298015224345986190 352176619462398 300694424939988242)) (.seq (.w4 291822890854057290 198792606432044510 102387637498484246 60307858538433526) (.w4 61152309244927258 61012697245623394 116745494249801410 248621184875561626))) (.seq (.seq (.w4 60731278023396618 198657727570844582 199077530339708246 199787428368551890) (.w4 138987802557580107 37514716225536110 634832708633378 292391106660335622)) (.seq (.w4 255371439056560242 36527144407078418 262126756880386438 327709107855756154) (.w4 277186175026266186 326304181136853838 102388380408679142 140958973497772174)))) (.seq (.seq (.seq (.w4 29629049044018602 240312845748473078 119986308824107802 198654630774515582) (.w4 322220320039307954 142507270617239510 49895594245068030 141381160152668046)) (.seq (.w4 221602030972898778 116752310247820630 28641021894501803 134903464706510702) (.w4 49335136257254798 130403636093330822 198938506563757506 85787910880044130))) (.seq (.seq (.w4 119986308824107962 189085164445175766 29629048973364642 198654630774515582) (.w4 138953439579940462 351638926241506726 117451509439864474 221602030972898778)) (.seq (.w4 116752310247820630 334015976399250858 340234323666339190 2607391005409386) (.seq (.w4 340274137878437530 209913827289146577 31036801756627770 15836577621022694) (.w4 45528596810506418 190070043218609434 234688938298117502 50599450259162518)))))) (.seq (.seq (.seq (.seq (.w4 114773773258261474 140952711314083694 244540184572011202 136163638141461898) (.w4 188805411750094602 60730766732498170 142501060020870054 189089227301260706)) (.seq (.w4 121811858963109402 339251459061386874 355714905930536494 198661528397486234) (.w4 50602289053607367 288305046305705150 136167585173939594 338266670068730286))) (.seq (.seq (.w4 188945840000931346 23436539204145110 199078947823878218 355714906024908334) (.w4 346149915068143770 244576953788861686 136172438563920757 244532887154532338)) (.seq (.w4 119984779944338886 275634450434823418 124769880318481662 120126209068565322) (.w4 340271625468843534 49755003543430573 65798931403710466 188805411750087082)))) (.seq (.seq (.seq (.w4 275634450434823418 100001319242505114 142641106139678398 124769553848276506) (.w4 340237192709606646 120126209068565322 2644937682658926 140949035119354381)) (.seq (.w4 200205178188923338 60731514279499282 96336642638814118 103379684629743286) (.w4 327717075019957966 142502782323854674 124769880247440638 120126209068565322))) (.seq (.seq (.w4 339251278678267406 40607087203820998 270856600015670798 34132485232987962) (.w4 118012599751614038 206823314787337074 130394642645846662 71702369600762)) (.seq (.w4 345590302473655630 36528712187319542 117446149256055286 339111219511623754) (.seq (.w4 35536892282216090 45959571295895574 140949035106369554 116745554395201994) (.w4 103379684601177542 96344811667523278 60026374938232502 249036839023485894))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189085164445175766 346147518570899326 199780612264365394 130358540072982038) (.w4 14425710671501046 16118744142253934 249036839023484570 60449691209631406)) (.seq (.w4 61294331076347570 119988709954356938 189085164445175766 355714906024905994) (.w4 346149915068143770 339152545963642102 140957998463264349 136167636926660718))) (.seq (.seq (.w4 339109634710898510 339258098895618122 248618869913357786 100001319389826314) (.w4 221602031177238206 142641106019620366 346149623031207450 210054885851630838)) (.seq (.w4 327151530960554574 17244583668292730 134900947777690030 87471022648395902) (.w4 339674242440302202 188945840130564586 75930110721990298 142641106139678398)))) (.seq (.seq (.seq (.w4 23438562232440346 355717925379444186 117455997616461978 134872017984624142) (.w4 87048775936845282 189089227613736734 221602031061505562 116752310247820630)) (.seq (.w4 190771420228920715 50041353355075654 2754704019883382 134904431117665342) (.w4 87048775885983666 188943739761923602 189089227332849622 124764498653419034))) (.seq (.seq (.w4 198654630774515582 242955638860883566 288028051157095730 45389276974882862) (.w4 234681305873319026 338266670069386954 198938506467149182 119988709830235382)) (.seq (.w4 275635485620637654 124767530971370750 355721550349929718 198661528397486234) (.seq (.w4 65831968382163831 338266708723437305 38217776679944302 77480310285471666) (.w4 198802021092101310 102394934505969174 98174356241450686 240319094751037126)))))) (.seq (.seq (.seq (.seq (.w4 189085164445175766 116745554193616210 120126209068568134 338163062601492078) (.w4 136173843018223353 198792868700292474 189089227332851222 116745554193618458)) (.seq (.w4 221602031260209090 338026826314485078 775445661950669 199496049041801222) (.w4 17250618364199506 134897000729609610 141373463571664670 188950396908152198))) (.seq (.seq (.w4 122799533997366938 221602031061500570 116752310247820630 210056974294099339) (.w4 92818360120450274 237220967489408322 256504056482305430 141934360520492978)) (.seq (.w4 339680203854909050 140952835903529450 282952804305666538 188945839941294922) (.w4 75931162833394350 249036839021513622 60026374955403434 60307858538432694)))) (.seq (.seq (.seq (.w4 61152309244927258 142641106212955078 116745554101080018 141381125821238854) (.w4 346147518570899326 275634489165944334 141619493360964862 114634869743354610)) (.seq (.w4 270576104318763878 4717040389656430 339669930414506978 141934248911380970) (.w4 240315027536160098 60449691254065186 122797111703832242 275634489187173018))) (.seq (.seq (.w4 60026374971135582 62423894529218166 116745554188635718 118573801471157642) (.w4 327714841636571454 119984771375638398 61152309244923222 346149927974020038)) (.seq (.w4 65346702445318098 101831503783594046 120261345719552154 201471682619580906) (.seq (.w4 118573728441768142 102388758370650430 249036838998443998 326301698611415710) (.w4 78498191760362214 0 0 0))))))))
def a22 : List (Nat × Nat) := [(834,1134950541974577181),(467,653419577191570005955548614679270654091360),(2402,9297956218458681745473),(557,5874004907278406292450200267912285401489424219710981130542286991372137759895495868432)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142644778177864645 119984479244195354 355717925379444186 117455997616461978) (.w4 130360494422038030 332217470676967706 66219528759347910 249036839023478818)) (.seq (.w4 96336642638809758 103379684629743286 327717075019957966 142502782323854674) (.w4 136167834593334526 117449357543278774 120126209068568026 217267060646286862))) (.seq (.seq (.w4 138985852837635389 322222141170590082 189085164445175766 117449357593873882) (.w4 140950989158944690 120126209068570654 288694403667006990 233279991299771718)) (.seq (.w4 4717040233679510 83248129382485262 249036838993856546 60026374971133266) (.w4 142502782323860422 116745554193618174 136173838752091718 120126209068566710)))) (.seq (.seq (.seq (.w4 342596861569738350 249180054737063238 76492759892698298 60730543616888078) (.w4 199077530339711910 116745554255351762 141381125821238854 217232430075678494)) (.seq (.w4 198654630774515582 45257386050823790 293512333375242638 36527144333806278) (.w4 3733857844792794 198941629048888986 355724458037417498 198661528397486234))) (.seq (.seq (.w4 297737675223895387 188803002200167958 275634484794561786 138106180048065790) (.w4 56790271691524606 118150880391141810 19359786277733174 61719154822553838)) (.seq (.w4 60168194940144086 282677256190232234 344455004915571530 115479432109690274) (.seq (.w4 255371885936447398 107744548482256218 119986308824107926 322220345809898362) (.w4 134896966473158614 198936771545208862 275644827163230314 355718316298147070)))))) (.seq (.seq (.seq (.seq (.w4 346149915068143770 51730336361520995 138137472167248614 88041214183014578) (.w4 91839992532762962 118290398156491310 71567209771638626 188805407330862910)) (.seq (.w4 88174856162317562 117449357593873882 236369327121436526 53411450974440546) (.w4 246366765236948922 326304168256408938 102388380408679142 275634484763108794))) (.seq (.seq (.w4 37087405749508950 301111604015988738 255371885649532438 327717560426499418) (.w4 249036839020334070 61152309244923218 142502782323860422 342629394819912958)) (.seq (.w4 221602031147618042 53455624860011862 57781219430958669 45670717278453778) (.w4 198800878767505666 275634484874908922 199079248495318270 282679286668034950)))) (.seq (.seq (.seq (.w4 119418561402308590 53412451742056998 101827260283950354 64249788108965722) (.w4 60870825673434170 117449357593873882 339955644475576094 246223639859364506)) (.seq (.w4 37084931718453934 31740051303890946 115479432133935606 301107940404563878) (.w4 255371885623449110 107744548482256218 119986308824107926 322220345809898362))) (.seq (.seq (.w4 141938071433711574 217232430321700474 198654630774515582 199078947823887982) (.w4 121677929012988058 141942946200886362 104360135718147606 103375346888541886)) (.seq (.w4 142647277832701646 128567258404163538 2748695632481546 130393396980158202) (.seq (.w4 120126209068574218 189089227483850350 66783800754411034 45108583496228250) (.w4 355423687344950 192178271176688166 300694433523630662 141652305764488474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308435420880381370 107172024772529338 16117648931753894 342629394691727726) (.w4 217232430231519310 198796016669626142 275635485711734006 60731411043911714)) (.seq (.w4 96336642638814118 103379684629743286 327717075019957966 142502782323854674) (.w4 124764498653418750 221602031065042166 198654549286128982 90427698649343370))) (.seq (.seq (.w4 270287229014839098 138137480539603930 133210014928543278 94648544420891454) (.w4 138981879783425314 339951448253859214 327710855852918106 60731350893921294)) (.seq (.w4 60026374955408294 326301732972202874 322220337219701478 119983057610152622) (.w4 116745554193616202 136164686180853130 117449357807134162 35395755460070670)))) (.seq (.seq (.seq (.w4 3735644677013518 353396386234418 188946149321278738 340518654592356282) (.w4 318845111389331810 199078947823882162 120126209068565146 312192487571002894)) (.seq (.w4 233276572505801458 50880718824742434 140949674879029178 300693330032263182) (.w4 73256403207919154 95634785028998846 142647277831653038 116745554193616850))) (.seq (.seq (.w4 141944307596993930 189089227430503270 355717925292545562 117455997616461978) (.w4 287712342002046478 318849866144220482 188803006568530026 189089227332850938)) (.seq (.w4 38210943314892314 94935039358504882 239750466922809098 211765542725274) (.seq (.w4 137152923793696154 62425358934415846 198938506746597114 83254636089648226) (.w4 249036838993856546 60026374971133266 142502782323860422 23436539281609982)))))) (.seq (.seq (.seq (.seq (.w4 76495139251365258 117449357782093434 120126209068568026 338301300631868942) (.w4 49473558720220957 130395617590969722 128574014403191654 120126209068568026)) (.seq (.w4 117448997030270478 129833242974260699 73256403270173746 221602031177238206) (.w4 95634784908940814 142647277831653038 189085164582147610 127868299723312355))) (.seq (.seq (.w4 221602030946421986 116083807178132822 127304383484988949 270999982165954098) (.w4 86487346396335258 60731715954484238 198657727570844582 61012697053465942)) (.seq (.w4 199077530528057026 338162770567046766 113506899871999025 324762073164615394) (.w4 249036839029639202 120125508863993726 60870825673428306 346149927974020038)))) (.seq (.seq (.seq (.w4 129383256079405010 116048377928288666 121671482328553002 142645044449315206) (.w4 355719772239369754 119989272406857882 264242113313871374 338125408585058458)) (.seq (.w4 249036839003033158 45248612233186690 292108042391719150 199641893410906098) (.w4 275635833414293010 199077530451772578 198654630774515582 119989272471080914))) (.seq (.seq (.w4 493850417897826 45288396655500278 123078694030871993 122372627071962566) (.w4 41589643873819862 287737810013724782 49189262095753570 198938506476201434)) (.seq (.w4 275635485711734010 355721601819281986 119982374762518682 189085164445175766) (.seq (.w4 117448996822263406 199923694806306266 42016602371033667 124913804662474058) (.w4 340975862370869618 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1750,822025434940093145803947089951),(410,5152046512671567578736171218903071),(886,1134975281120518209),(824,849310730251346460078650169227684230142957792058114880383525192974364),(913,4794984200396763469564600128969599014922338332),(656,76166496099825290880491550),(2422,466918939949129722818502164982718866244346493178346042862177836715954702584610832)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198936208704742873 124767367691572474 123640703282124338 346147518570899326) (.w4 294327678340107510 118430680469153214 199078947823882198 124767367599033590)) (.seq (.w4 100560442575586687 240319094810151042 221602031130709974 189085164444781910) (.w4 325141122268079726 76640777371458734 319688990901077938 41730059014570778))) (.seq (.seq (.w4 326725891280412658 340940184364320134 123078693926536574 240317673236141590) (.w4 249036838993856478 120125508863993726 98166229987429714 142647277832439494)) (.seq (.w4 189085164582147610 117446149253303714 199923694806306266 31041503589534274) (.w4 51446048154387134 271983075364635378 5841368161518870 307022913213636594)))) (.seq (.seq (.seq (.w4 119418591685969286 327152561862414038 198936079839599738 75930110674146550) (.w4 23436444912780990 302666386197384458 301952730200086058 199077530451779226)) (.seq (.w4 198654630774515582 119989272471080914 124765065660929594 31041503629905314) (.w4 26530586563773118 87476631984480210 27937128323157730 271983075364503566))) (.seq (.seq (.w4 34974513586832662 300694424937235142 198941796422844418 119707067349800182) (.w4 302666386260689562 301952730200086058 199077530451779226 198654630774515582)) (.seq (.w4 119989272471080914 124765065660929594 47646100637453730 135469116140627454) (.seq (.w4 355719767996960474 346149915068143770 124765065660927394 87470254048055003) (.w4 92823479714121686 73256403286691134 60168194934113982 92397745555572394)))))) (.seq (.seq (.seq (.seq (.w4 301955874324415870 199077530451779226 198654630774515582 119989272471080914) (.w4 124765065660929594 90848764292205986 31033606291263978 162345655805350418)) (.seq (.w4 163893660799537638 197952081446113678 166145340358988126 167974876169441574) (.w4 169663683081867506 171352477108998342 173744971463069854 175574520159211638))) (.seq (.seq (.w4 177544810638413902 178957554232397870 179233613257052190 144471483720732706) (.w4 172765203545134486 203586726266865722 117315058266741338 324756829138916882)) (.seq (.w4 61293914326899374 60870825673426634 96762961192231878 275635485719856830) (.w4 143064035766243330 200203438908444634 41456366655837746 198941220893425674)))) (.seq (.seq (.seq (.w4 183597617858286842 355724002695779398 346149927974014290 184723573607174098) (.w4 221599960961586318 287916609648397654 185568629770228901 16507718803985566)) (.seq (.w4 52855317214465310 188945848453498326 127719745476003255 127163624430961402) (.w4 324757520492338822 322220345809897974 189085164445175766 117449254427757814))) (.seq (.seq (.w4 346147518570899326 306596620543661582 31041503627021786 29203838633312958) (.w4 204422771730222386 94795483987125286 24146235498630706 633333756002502)) (.seq (.w4 210199739123433482 40885634126906646 15129788975088610 300694424932647078) (.seq (.w4 306598136797790210 240031658466937270 198793856459542050 327713007804814870) (.w4 60731277870310342 23436354598017958 117737326498483466 302657332641464738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221602031078152878 346148201449327958 189089227485285714 122797266117662234) (.w4 302697245677522290 30610947081184661 49754935103914802 130115722973743694)) (.seq (.w4 120126209068573082 189089227621209614 92397968703165978 87468493018800539) (.w4 141517138861952586 60730461833339290 198657727570844582 60168194813922646))) (.seq (.seq (.w4 346148205859374762 49472046912311250 189089227616750962 4688759004927514) (.w4 133634194541971894 301250116510224150 85781734760587674 221602031177238206)) (.seq (.w4 95634784908940814 142647277831653038 121671142966109806 275644788433160770) (.w4 302694960754136318 300689223765139733 293509546031644686 117446548752507250)))) (.seq (.seq (.seq (.w4 92400262292248122 189089227616748926 118575141467002394 62417111643693466) (.w4 211749993477934306 304205535034540850 117451200211390170 341360287772907050)) (.seq (.w4 240317673341390098 221602031130709974 189085164444781910 199923711911470702) (.w4 118575081414526122 86487293764936090 95353519201159594 1200351125507658))) (.seq (.seq (.w4 42019355236049306 142644778361497062 120126209068570138 346149623031207438) (.w4 124767367691570514 49472046989121082 128713626485695975 198654630774515582)) (.seq (.w4 188237900472460910 116745331058870850 41589201544323483 97319988510133510) (.seq (.w4 188949271767876994 199078947823879182 199642236939209994 293544726104184370) (.w4 77478948777696333 141093650787405566 1202013451657366 355721601819281242)))))) (.seq (.seq (.seq (.seq (.w4 119982374762518682 189085164445175766 92397745364215406 302694771908085118) (.w4 291827963204272405 29485979416339902 198938506541858894 36525731353529682)) (.seq (.w4 122799533997366938 200202884783342234 329400211488085546 134484945904011974) (.w4 134619485801877082 249036839018503834 60870825673434170 199077530451780550))) (.seq (.seq (.w4 198654630774515582 119989272471080914 199642236932391578 302666386197383746) (.w4 100561162937927006 327115372597810890 87472581955492986 102388758386513610)) (.seq (.w4 95638723338635374 98174356065420974 240319094751037126 221602031130709974) (.seq (.w4 189085164444781910 37759096646608494 205269597584427446 249036838991366462) (.w4 120125508863993726 60026374971133266 346149927974020038 205302716132429778))))) (.seq (.seq (.seq (.w4 244991117241424689 141093650747301069 270997509409906199 322220311449111198) (.w4 249036839000672290 189085164445175766 346147518570899326 331759709894151506)) (.seq (.w4 126878760734362818 73256403414488778 95638723338636126 98174356065420974) (.w4 240319094751037126 221602031130709974 189085164444781910 331759709820888686))) (.seq (.seq (.w4 126878760734362818 249036839018499658 60870825673434170 199077530451780550) (.w4 198654630774515582 119989272471080914 329434237554435287 49751636574934945)) (.seq (.w4 329400238414172078 249036839018499262 60870825673434170 199077530451780550) (.seq (.w4 198654630774515582 119989272471080914 28781531595083082 307025326039076314) (.w4 140812034001535846 221602031071727518 127503702 0))))))))
def a24 : List (Nat × Nat) := [(544,347128061106781790405275179976842591969296),(351,76167639797957860872691742),(1454,13074084974562320473),(637,12655801926864606902350997094572835595088840710007597987889176),(8,60452821916343208816214060),(2425,76166422249798601259098142),(2085,41874251885785413275377809453664796702),(2150,623974674399972809645194838046),(343,76166422168732707649331230),(1422,76168672815625988607582238),(1740,7379422795345221648414),(1925,338265654680764750276902350738211890796780900305027100),(1458,1929211844383325847248049041969059015149453328),(2357,3164414938866349167337821993943068),(2340,79763131981392822992620680501699682400),(973,190836674929789513774467431806985042138827498849837115),(972,754957499939062569228448044516432763801333024689149374464124839747632)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119707797503282993 124764661769637282 30610406113447731 136871388703171082) (.w4 62424551719766622 119275899898504406 73263696321779402 355721601819281658)) (.seq (.w4 119982374762518682 189085164445175766 23436354600904302 49472046919126282) (.w4 200200552788600294 293510701413737959 302662078617027978 355716821510194526))) (.seq (.seq (.w4 346149915068143770 135462501868538435 127477126987451998 43564594273789557) (.w4 244959596439733418 248474464714296594 275635485793129722 249036839003031870)) (.seq (.w4 120125508863993726 61152309244923218 346149927974020038 211149000919683026) (.w4 137570897028514522 94931664560792954 97042666753690950 63410019090113582)))) (.seq (.seq (.seq (.w4 62424658971272226 66224322103809270 116745494061189230 1199238706954906) (.w4 60026374971133478 60730766766711750 142502782323858342 221602031057048830)) (.seq (.w4 117451496701234518 308253255030088050 117735200651543882 330804628206978262) (.w4 97323845229805790 127437832321699234 95634707603857778 73263696072476334))) (.seq (.seq (.w4 142645044449315134 119984479244195354 346147518570899326 217797844284184078) (.w4 127440765796814694 85781734760588386 355721601819282362 119982374762518682)) (.seq (.w4 322220311449111198 142507270617239510 301252336997963006 189793558002634202) (.seq (.w4 3880556668458534 199078947823881558 242667579706770074 97324081458383274) (.w4 198654630774515582 301252178083522158 309942104803577306 55802416324224638)))))) (.seq (.seq (.seq (.seq (.w4 355724002835244326 142641106092759194 36525044115514990 122658796509011610) (.w4 188946149238447762 17670669312038134 275362222756668306 97323587415245638)) (.seq (.w4 188943739761923602 199078947823879182 92397968615607714 320389431506930383) (.w4 198938506716192754 23433906531142994 275634454806072794 139093150647784702))) (.seq (.seq (.w4 355718307654599798 346149915068143770 87048144670458999 326307466753018718) (.w4 322220337219701478 355720077182180014 142502769417984154 87084982701855998)) (.seq (.w4 138701087658548945 188239047233703702 244962925322896502 29493229334766806) (.w4 75936286771445838 221602031177238206 142641106019620366 346149623031207450)))) (.seq (.seq (.seq (.w4 92397968703163638 330807543487236814 291820636238184558 116464375490741418) (.w4 327150251191115562 135039954456222842 134619292530183906 75930999624638106)) (.seq (.w4 98174356241450686 240319094751037126 221602031130709974 189085164444781910) (.w4 237326521581774446 122380877710301702 1206630369270698 206958365758005714))) (.seq (.seq (.w4 3876021153890318 43137433940462834 47648816273891894 188945840000931346) (.w4 275635485711737870 75930952379992382 355721601819282610 119982374762518682)) (.seq (.w4 322220311449111198 142507270617239510 38073186505528574 118433566612063402) (.seq (.w4 116640001071713546 1200239601323877 324758070248020570 60731715954477374) (.w4 198657727570844582 60168194813922646 199077530528057002 206995431419881070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119563740049902745 327713557495218770 60731715984630798 198657727570844582) (.w4 199077530339708246 105669233030926290 128708678757580933 120967094746156670)) (.seq (.w4 493249111983146 122372893513155710 308144732953453866 291824909618717234) (.w4 205266788594027762 36527140111981786 60730461833338522 198657727570844582))) (.seq (.seq (.w4 60168194813922646 199077530528057002 122799229011306094 124767367599033590) (.w4 259910570925820482 44826593202609321 43145435421934730 188800622995113478)) (.seq (.w4 199077530451779226 198654630774515582 119989272471080914 101825838481184939) (.w4 71712530054318790 271419365310799042 87470683565917934 83250543073365578)))) (.seq (.seq (.seq (.w4 60731350882256730 60026374971136934 60870825673434170 199077530451780550) (.w4 198654630774515582 119989272471080914 30610406113445723 23436354600903178)) (.seq (.w4 135847795980307722 30616148317505946 198654630774515582 259882224112707182) (.w4 116745330857151182 45818832508259746 211740820437794830 54254583121520050))) (.seq (.seq (.w4 188946149092435454 199078947823879182 135045894456641031 66221066468003418) (.w4 324759685087560550 355721601819282610 119982374762518682 189085164445175766)) (.seq (.w4 97323780800587374 329400194505215270 205273102282198782 249036839018505430) (.seq (.w4 60870825673434170 199077530451780550 198654630774515582 119989272471080914) (.w4 256501311999612619 134056578750810034 73261196464164442 355721601819281518)))))) (.seq (.seq (.seq (.seq (.w4 119982374762518682 189085164445175766 256498304264545902 206253458811588210) (.w4 73256403385915878 355721601819281518 119982374762518682 322220311449111198)) (.seq (.w4 142507270617239510 105590206588458238 301952833355976086 256638759241982518) (.w4 22172152526216302 130115770092558874 62420668896977470 83253558324043418))) (.seq (.seq (.w4 249036839017056646 120125508863993726 61152309244923218 346149927974020038) (.w4 38073186595573714 239151874101281962 324755446090632598 355721601819282610)) (.seq (.w4 119982374762518682 189085164445175766 14709804613740142 120973507240987922) (.seq (.w4 214278824204375730 40885608519896302 271703077856281630 128286122695133830) (.w4 327713003446799894 60730766955185166 198657727570844582 61294330943966550))))) (.seq (.seq (.seq (.w4 199077530528057034 122799229011306094 38070381891879578 116604571968930986) (.w4 97323587523907162 124771714110917898 139121676565777651 116605327813578314)) (.seq (.w4 259875416554671706 73256403252743462 221602031177238206 95634784908940814) (.w4 142647277831653038 189085164582147610 287705581730204938 47085088961529142))) (.seq (.seq (.w4 50735866699777290 38211690739074462 188945840000929158 198657727570846818) (.w4 142507270564678994 189089227332848982 38249219970897434 319828586135883205)) (.seq (.w4 45397196848827834 327713007814252050 85782039882433550 119986308824106786) (.seq (.w4 189085164445175766 117449190097620386 38213198173375954 221602031054031426) (.w4 85825247181737302 116467317707445853 199596162 0))))))))
def a25 : List (Nat × Nat) := [(656,9297658956144129351710),(905,338265654680696693138376822503365819303369446560874524),(224,9297731013738167279663),(2171,76166385279749260174696493),(618,5172611189530982640524706322161710),(217,5111404928486889768590730515046430),(385,623960470038182237709869219899),(859,5172603765817837164433604954677325),(691,76167676695949607919165470),(271,9297667980385948639297),(609,1272678526696859190861691715614),(1522,1523413076373007144027160515055197999185670515636164789169267877191754)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 124907413775386753 118571452364563526 83254636089642742 119986308824107042) (.seq (.w4 322220311449111198 189085164445175766 124486068810351258 92959728841327646) (.w4 123084260203236806 355716821499710158 346149915068143770 74629672893484278))) (.seq (.w4 230889833602029218 94789037222595822 326722197642087902 69316831605624250) (.seq (.w4 36528712000408146 60730543428411034 61012697053469606 199077530528057026) (.w4 124764498715152338 124486068803538346 116742912765005238 198654630774515582)))) (.seq (.seq (.w4 85779501334603374 53518048889479662 327713308303500162 119984771375638398) (.seq (.w4 120123795288035286 199078947823879182 294327034026200482 319828560105510166) (.w4 38213198167739638 117734946046708290 124069079216882890 70863243158035118))) (.seq (.seq (.w4 249036838993856290 60870825673428306 142502782323860422 123219255319926014) (.w4 355716821499710158 346149915068143770 300691435811835126 287739188659684610)) (.seq (.w4 198936247358653770 56932124829390074 28790009796690790 92395327279532422) (.w4 249036839029646350 120125508863993726 142502782323854674 116745494272087294))))) (.seq (.seq (.seq (.w4 47648419881258458 120125517524837250 3730658161399030 199078947823880770) (.seq (.w4 342523669800101382 47931558316417477 188946149230314826 221602031250513562) (.w4 199077530339710478 120125216732554862 192045170089039131 199923402611955586))) (.seq (.w4 301249532283266566 188805411750085426 199078947823883514 28818820502982050) (.seq (.w4 258326548545083973 124908307044961722 114359120040365518 221602031177238206) (.w4 60168937843398158 60870825673426602 346149927974020038 134447370413739986)))) (.seq (.seq (.w4 87056188986294826 326307466753018718 322220337219701478 355720077182180014) (.seq (.w4 142502769417984154 87084982701855998 126455281191820845 355724002775994054) (.w4 120123107955906714 103373517056575678 142647277832701646 189085164582147610))) (.seq (.seq (.w4 138558713842403519 249036839018505362 60870825673434170 199077530451780550) (.w4 198654630774515582 119989272471080914 270990628806887851 83254107847985578)) (.seq (.w4 355721601819281442 119982374762518682 322220311449111198 142507270617239510) (.w4 77481580701390078 120126209068568138 124767367899584014 126280640334204174)))))) (.seq (.seq (.seq (.seq (.w4 125153168455436434 128179023428520094 123078728242367909 307444623408041530) (.seq (.w4 291115539871113766 51581984158589610 351845920605162 188945839853208690) (.w4 198654630774515582 122794573266888302 3733127613451510 15270075495425530))) (.seq (.w4 275644616588853822 124766603258434814 55380203867243071 288020543385444910) (.seq (.w4 275640132827677246 355720077182180014 142502769417984154 122797120372020478) (.w4 92400253829584434 192178558665952730 41737454053070162 188805407307277930)))) (.seq (.seq (.w4 40081075216522906 123641652434636533 120126209068568018 252240563799528974) (.seq (.w4 87476619095641282 60731514091014462 60026374971136934 262125412511582898) (.w4 322220345809898362 142641106239038562 346149623031207450 61191685520693402))) (.seq (.seq (.w4 135041723990353041 60731350870986274 61012697245621158 142644778404873922) (.w4 120126209068570138 346149623031207438 1206405904305490 138701087720541938)) (.seq (.w4 29488302765706814 83247725499585874 355721601819281442 119982374762518682) (.w4 322220311449111198 116746095567507414 189089227617406218 199646390083196442))))) (.seq (.seq (.seq (.w4 135989100404345410 136308301290734882 221602031026506138 87232622065290582) (.seq (.w4 328561804909943461 201474177995578422 208933744851130082 188808869065065946) (.w4 55803988270978298 32168094983357738 206075879972340654 83253558324038062))) (.seq (.w4 60731411009570850 198657727570844582 60168194813922646 199077530528057002) (.seq (.w4 121814066592818798 135744196104062635 240313489893431814 355721601819282226) (.w4 119982374762518682 119707797450985430 275644809971436962 121668437189399806)))) (.seq (.seq (.w4 92400253829584434 94654607873379802 134091733112655574 124063869202145141) (.seq (.w4 119701324858461662 121809823075732802 60731716188709318 198657727570844582) (.w4 60307858538433878 142507270564684742 117446149253303714 121668437322566926))) (.seq (.seq (.w4 41736862289569110 40039817619120482 198800616614991410 122377338570083666) (.w4 287739192954791238 275640137122776438 124766603258434814 140670622288483867)) (.seq (.w4 120126209068568502 124598426434737678 140811381252236434 345160363130824302) (.w4 15587151675859626 0 0 0)))))))
def a26 : List (Nat × Nat) := [(656,1134950541974577182),(204,1134950541974577211),(914,628949708224113584241740718145),(548,60452231539468055744151576),(910,60452231485397920569851928),(284,18963815909409189109791),(884,2920944305373766463440329168355344),(432,328056296525069218024934504789929737158684),(349,76166422299353590457278529),(330,47136237872061977212299537392997685607383712530463),(235,5801001906877224140453906300911620),(952,381668780436732661586125221206090204742089973436891180),(1414,76166422299338197160173614),(2459,72540198296877859668090957),(110,1210573092412530839662910219662513337968919455934480560605659174585327350935923897126499465248900975698793200092914581520)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 46 then (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04284850105720902c8053c0a7714e029ac5320a63123422ac29f053d0a78135c259044d087010d420d840c081610281cc833006000b2c132024d048207b00f28137025c048806d80610034006400c0014 else 0x286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f5) else (if page < 3 then 0x28e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435 else (if page < 4 then 0x296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a4994912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b1475 else 0x29ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6))) else (if page < 8 then (if page < 6 then 0x2a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f6 else (if page < 7 then 0x2aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b9536 else 0x2b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb9576)) else (if page < 9 then 0x2bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b6 else (if page < 10 then 0x2c6c58d4b1a16332c6458c4b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f6 else 0x2cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c1637)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c1677 else (if page < 13 then 0x2dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b7 else 0x2e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f8)) else (if page < 15 then 0x2ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c9738 else (if page < 16 then 0x2f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd1779 else 0x2ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b9))) else (if page < 20 then (if page < 18 then 0x307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97f9 else (if page < 19 then 0x30fc61f4c3e187b30f461e4c3c187730ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d185930ae6158c2a985330a46144c28184f309c6134c26184b30946124c241847308c6110c21984230826100c1f983e307a60f0c1d983a else 0x3190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9316e62d8c5a98b3316262c0c5718ac315662a8c5498a8314c6294c5198a231426280c4f989e313a626cc4d1899312e6258c4a989431266248c489890311e6238c46988c31166228c449887310c6214c42188331046204c40187f)) else (if page < 21 then 0x32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c2637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c9 else (if page < 22 then 0x32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a else 0x3318662ccc519893310661ccc319853308660ccc11981330065fccbf197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d else 0x341a682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd) else (if page < 26 then 0x349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e else (if page < 27 then 0x351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e else 0x359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e))) else (if page < 31 then (if page < 29 then 0x361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace else (if page < 30 then 0x369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e else 0x371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f)) else (if page < 32 then 0x379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f else (if page < 33 then 0x3828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737aa6f48de89bd0 else 0x38a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c15)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x3928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c55 else (if page < 36 then 0x39a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c95 else 0x3a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd5)) else (if page < 38 then 0x3aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d15 else (if page < 39 then 0x3b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d55 else 0x3ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d95))) else (if page < 43 then (if page < 41 then 0x3c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd5 else (if page < 42 then 0x3ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878acf151e293c50789cf131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e15 else 0x3d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e55)) else (if page < 44 then 0x3daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e95 else (if page < 45 then 0x3e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b70f6d9eda3db27b60f6b9ed6 else 0x3eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f17)))))) else (if page < 69 then (if page < 57 then (if page < 51 then (if page < 48 then (if page < 47 then 0x3f307e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f58 else 0x3fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f99) else (if page < 49 then 0x4030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd9 else (if page < 50 then 0x40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d2019 else 0x4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a))) else (if page < 54 then (if page < 52 then 0x41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a else (if page < 53 then 0x4234846508c2116422a8451089a11242228441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da else 0x42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a90942127424c8495092212342448485090211f423c847508e211b)) else (if page < 55 then 0x4338866d0cd2199432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c else (if page < 56 then 0x43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d else 0x443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de)))) else (if page < 63 then (if page < 60 then (if page < 58 then 0x44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e else (if page < 59 then 0x453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45168a29144a288450e8a19142a28345048a05140227f44fc89f513e227b44f489e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e else 0x45be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0)) else (if page < 61 then 0x46468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30346008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e445c68b89170a2e0 else (if page < 62 then 0x46c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a324 else 0x474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c3a38547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146de8db91b6a36c46d68da91b4a36846ce8d991b2a364))) else (if page < 66 then (if page < 64 then 0x47cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7 else (if page < 65 then 0x484e9099212a42448469089210a420483e907920ea41c4836906920ca418482e905920aa41448269049208a410481e9039206a40c48169029204a408480e9019202a40448069009200a40047fe8ff91fea3fc47f68fe91fca3f847ee8fd91faa3f447e68fc91f8a3f047de8fb51f623eb47d48fa51f423e7 else 0x48ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa45448a69149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a430485e90b9216a42c485690a9214a428)) else (if page < 67 then 0x494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a468 else (if page < 68 then 0x49d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd258a4b0495e92b9256a4ac495692a9254a4a8 else 0x4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a16942928425074a0c941528225034a04940528024ff49fc93f527e24fb49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea))))) else (if page < 81 then (if page < 75 then (if page < 72 then (if page < 70 then 0x4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129f253d4a7894ed29d25394a7094dd29b25354a6894c9298a5304a5e94b9296a52c else (if page < 71 then 0x4b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b40967d2cf259c4b3696652cc25974b2c96552c9a5924b22963d2c7258c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bc25774aec95d52b9a5724ae295c12b7a56e else 0x4bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25ba4b7296e12dba5b6)) else (if page < 73 then 0x4c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261f4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f7 else (if page < 74 then 0x4cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c2637 else 0x4d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca678))) else (if page < 78 then (if page < 76 then 0x4dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b8 else (if page < 77 then 0x4e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f8 else 0x4ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca738)) else (if page < 79 then 0x4f769ee93dca7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd2779 else (if page < 80 then 0x500ca015400a8004ffc9ff53fe27fb4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8a9f113e1a7c24f829efd3dea7bc else 0x50a2a141427a84e509aa131425a84a5092a121423a846508aa111421a8425082a10141fa83e507aa0f141da83a5072a0e141ba836506aa0d1419a8325062a0c1417a82d5058a0ad41528295050a09d41328245046a089410a81f503aa06d40ca818502ea05940aa8145024a045407a80c5014a0254042807)))) else (if page < 87 then (if page < 84 then (if page < 82 then 0x5124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542da85a50b2a16142ba85650aaa151429a852 else (if page < 83 then 0x51aaa351469a8d251a2a34146728cd5198a32d46528c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8516ea2d945aa8b35164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a2893 else 0x5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028ff51fca3f547e28fb51f4a3e547c28f751eca3d547a28f351dea3b9476a8ec51d6a3a9474a8e851cea39547228e351c2a38146fa8de51baa37146da8da51b2a36146ba8d6)) else (if page < 85 then 0x52b4a5654ac295752aca5554aa295352a4a5454a8294f529ca5354a6294b5294a5254a42947528ca5154a229435284a5054a0293f527ca4f549e293b5274a4e549c2937526ca4d549a29335264a4c5498292f525ca4b5496292b5254a4a54942927524ca49549229235244a485490291f523ca47548e291b else (if page < 86 then 0x5338a6694cc2997532ca6554ca29935324a6454c8298f531ca6354c6298b5314a6254c42987530ca6154c229835304a6054c0297f52fca5f54be297b52f4a5e54bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296b52d4a5a54b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b else 0x53c2a7814ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e229c35384a7054e029bf537ca6f54de29bb5374a6e54dc29b7536ca6d54da29b35364a6c54d829af535ca6b54d629ab5354a6a54d429a7534ca6954d229a35344a6854cfa99e))) else (if page < 90 then (if page < 88 then 0x5456a8a9514aa28544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541aa831505aa08540ea8115012a0053fea7f54fe29fb53f4a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea53d2a7a14f3a9e653caa7914f1a9e2 else (if page < 89 then 0x54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6054bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c5476a8e951caa38546ea8d951aaa345466a8c9518aa30545ea8b9516aa2c else 0x5880b8f9961b086637cba098b5307a621ecce584733bd6118c42d6d1acf25d8cc65d9be2dee599ecb7d9fcb29763e4c1b9977b1ba5a3ccde5877ad326844aff59132bf86236d305a0233a2698ab825952b01d6988d30da612a9154fca9f153daa7a54f2a9e153baa7654eaa9d1539aa7254e0a9bd5372a6d)) else (if page < 91 then 0x56fab9f18bab3656784c9a18a934935a5ab3959d8b423590eaf595dbabb15ae0b3098b3b2a15c32d1f55a4aca16104ce1561e333e6050af25824b07f66a2b9156ab31215aa0cae16ceb05f6910c865710b2eb6112b8e957fb4ac6696ce215a02b2266fad2f959fb48a66aece29a5d2da4693aaf9d57dac10 else (if page < 92 then 0x5902c6f565d2e295b6cae35a36b43c683ebb3d90d2e1b6582c7919622fc1616aacb18d1b07463d2ba916752d2e6456bc9d5f9b38b6624c57563db3535b18cd1d921ab0868aeb8915a434356680c3019372b50578cd139a14b32c595ac1f5727b4205c9aac919dab169589ac79d5e533e564becd719552d7d else 0x2b556904c1b574fabd25862b11164bae5b5806b9d5685ae795766b5dd5fb2e4258d0cd895e3ae706816d07193631b355dec25573c2e5d)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10983 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10983)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 29, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5917) : wantedMask i=outRhs i := by
  by_cases he0_46 : i<2944
  · by_cases he0_23 : i<1472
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
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
        · by_cases he17_20 : i<1280
          · by_cases he17_18 : i<1152
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · by_cases he18_19 : i<1216
              · have h := outPg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := outPg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases he21_22 : i<1408
              · have h := outPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
    · by_cases he23_34 : i<2176
      · by_cases he23_28 : i<1792
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases he26_27 : i<1728
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
        · by_cases he28_31 : i<1984
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
      · by_cases he34_40 : i<2560
        · by_cases he34_37 : i<2368
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · by_cases he35_36 : i<2304
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
          · by_cases he37_38 : i<2432
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · by_cases he38_39 : i<2496
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := outPg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
        · by_cases he40_43 : i<2752
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · by_cases he41_42 : i<2688
              · have h := outPg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := outPg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
          · by_cases he43_44 : i<2816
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
  · by_cases he46_69 : i<4416
    · by_cases he46_57 : i<3648
      · by_cases he46_51 : i<3264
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
        · by_cases he51_54 : i<3456
          · by_cases he51_52 : i<3328
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · by_cases he52_53 : i<3392
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
      · by_cases he57_63 : i<4032
        · by_cases he57_60 : i<3840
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
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_66 : i<4224
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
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
    · by_cases he69_81 : i<5184
      · by_cases he69_75 : i<4800
        · by_cases he69_72 : i<4608
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
          · by_cases he72_73 : i<4672
            · have h := outPg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_78 : i<4992
          · by_cases he75_76 : i<4864
            · have h := outPg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases he76_77 : i<4928
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases he78_79 : i<5056
            · have h := outPg78 ⟨i-4992,by omega⟩
              rw [show 4992+(i-4992)=i by omega] at h
              exact h
            · by_cases he79_80 : i<5120
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
      · by_cases he81_87 : i<5568
        · by_cases he81_84 : i<5376
          · by_cases he81_82 : i<5248
            · have h := outPg81 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases he82_83 : i<5312
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
          · by_cases he84_85 : i<5440
            · have h := outPg84 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
        · by_cases he87_90 : i<5760
          · by_cases he87_88 : i<5632
            · have h := outPg87 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
          · by_cases he90_91 : i<5824
            · have h := outPg90 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases he91_92 : i<5888
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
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
