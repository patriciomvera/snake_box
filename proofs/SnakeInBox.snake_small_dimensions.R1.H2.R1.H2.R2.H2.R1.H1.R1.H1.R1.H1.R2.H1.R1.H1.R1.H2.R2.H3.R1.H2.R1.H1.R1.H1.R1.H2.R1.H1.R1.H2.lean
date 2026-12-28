import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 40).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3640d8035c0d603500d2033c0ce032c0c803180c503100c002fc0b902dc0b602bc0ad02ac0a702980a1028009a02540930248091024008e022c08a0224087020406f01b406b018c060017c05e017405c01680490118045011004300fc03b00b002b0094024006c01a00640180058014 else 0x69c198065c1960650192063c18c062c185061018205bc16e05b01640578157053414b05241460514144050c142050414004f813d04f013b04e813804dc13504d013204c413004bc12e04b412c04a812704981250490123048810d04281090420104040c10104000ff03a00dd036c0da) else (if page < 3 then 0x988261097c25e097425c0968258094825008f023708b8226087421c086c218085c211084020f083820c082c208081c205080820007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f107c01ee07b41ec07ac1ea07a41e707941e4078c1e207801c607101c307081c106fc1be06e81af else (if page < 4 then 0xb9c2e60b902df0b782dd0b602d70b582d50b502d30b482d10b402ce0b342cc0b2c2ca0b242c80b1c2c60b142c40af82bc0ad82b50acc2b20ac42b00abc2ad0ab02ab0aa82a90a9c2a60a902a00a7c29e0a742980a582940a4c27909dc27109c026f09b826b09a8269099c2650990263 else 0xfa83e60f903e00f7c3dd0f703ce0f2c3ca0f243c80f1c3c60f003ba0ee03b60ed43b10eb03ab0ea839a0e643940e283890e203870e183750db836c0dac3690da03510d3834d0cdc3330c9c3250c903160c503130c183050c103030c043000bf82fd0bf02fb0be82f90bc82ef0bb02ea))) else (if page < 7 then (if page < 6 then 0x12c04ac12a04a6126c49a125c49612504921238488120c47d11ec47911e047511d047211b4461118045f116c4591150453114444f113844c112c4481118444110c442110043910e043610d443410c842f10b442b107c40c102c40a10244080fec3fa0fe43f80fdc3f60fd43f30fc83f0 else 0x14f053b14e853914e053714a85291490521147c51d147051b146051614505131448511144050f143850d143050b1428509142050714185051410502140450013fc4fe13f04fa13b44ec13ac4ea13a44e8139c4e613904d8135c4d6134c4cd13044bd12ec4ba12e44b712d44b412cc4b2) else (if page < 8 then 0x199866519906631984660197c65e197465c196c65a1964658195c653192c64a1924648191063c18e063518c062a18a0620185060d1828609182060017f45fa17e45f217a85e917445c817085bb16cc5ae16a85a916a05941640585160458015fc57815ac54d1518541150053f14f853d else (if page < 9 then 0x1e4078f1e3878c1e287891e207871e187851e107821dcc76f1db07691da075f1d7875d1d647551d307471d0c73e1ce07341cc472a1ca47281c8071f1c7871d1c7071b1c4c70c1c2c70a1c247081c1c7001bd46cc1b206be1ac46ab1a9c6a61a546891a0c67419c466c19a866919a0667 else 0x211883420ac82720908232088821208081d207080c202c80720047ff1ff87fd1ff07fb1fe87f91fe07f71fd87f51fd07f31fc87f11fc07ef1fb87ed1fb07eb1fa87e61f8c7de1f747db1f607d51f507d21f3c7ce1f307cb1f247c51ef47bc1eec7ba1ed07a81e5c7961e547941e4c792)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x263897c25cc97225c096f25b496c25ac966257895a255c9552550950253493d24e092e24689162450912241c90023e88f523c48ef23b88ec23ac8e823908e1236c8da23648d723588d423488ce232c8bb22e88b722d88ab2264891223c88d223088b2228889222088321c886f214084f else 0x2990a632988a612980a5f2978a5c296ca5a2960a512938a4d2930a48291ca462914a44290ca422904a4028fca3e28f4a3c28eca3a28e4a3828dca3628d4a3128b0a29289ca1c283ca0a27b49e427889e127809d427409c727089c126f09b926c09aa269499c26609972658995264c992) else (if page < 13 then 0x2cc0b2f2cb0b2b2ca8b292ca0b252c90b152c50b102c3cb0b2c28b052c10aff2bf8af62bccaf22b38acd2b14ac42af4abc2a3ca8e2a34a8c2a2ca8a2a1ca862a14a842a0ca8229fca7e29f4a7c29eca7a29e4a7829dca7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca66 else (if page < 14 then 0x3bb8eed3ba4edc3b6ced53770ddb3768dd73754dd4374cdd03704dbd36f0db836dcdb336c8dad36b0da635d0d7335c8d6f35b8d6d35b0d68359cd593560d54354cd4f3524d44350cd3d34e8d153450d053410d0033fccfe33f4cf933e0ceb33a8ce63394cdb3368cd432b4cac3294b31 else 0x3ff8ffd3ff0ff93fe0feb3fa8fde3f68fd93f60fd73f4cfd23f14fc43f00fbf3eccfae3eb4fa73e98f983e5cf913dfcf7e3df4f7a3de4f783ddcf763dccf723d8cf623d74f5c3d5cf533d48f3e3cdcf353cccf303cbcf2e3cb4f283c8cf1e3c64f143c20f073c18f033c08f003bf0efb))) else (if page < 17 then (if page < 16 then 0x48351fc47b11dd473d1c346d51a5465d18945ed16c457d158453513244b5123445910843f50f043910cd430d0ba42cd0ad42a50a64295087421908541f907d41f107941e107741d107341c907141a906941a1064418d06040a102740990234085020407d01c406d00540110034000fff else 0x506141750594155051411504140e50194055011403500940150013ff4ff93fd4ff13fb4fe93f94fe13f74fd53f44fcd3f24fbd3ee4fb53ec4da93644d593494cfd3384cb13224c7d3164c212fb4bbd2e74b592c64ae52b44a9d2a34a6128d4a1927c49c9262496124e49052384881219) else (if page < 18 then 0x5215484520d482520547e51f547c51d947351c947151c146f51b946d51b146b51a946851914635185460517d45e517545c516d45a5165458515d45551514535149450513d44e513544c512d4475119445511143550c542e50b142b50a942950a142750994255085420507941c5069419 else (if page < 19 then 0x54915235469516544150253e94f953e14ee53b54eb53a54e653914e353814d953494d0533d4c753194c553114c353054c052f94bc52e94b952e14b752d94b152c14af52b94aa52954a4528d4a2528549f527949d526549652514935249491524148e523548c522d48a5225488521d486 else 0x59696585949650593564a5925645590563658d1633587d61e58656165851613583560b581d604580d5ff57f95f957cd5f257b95e757995e357895dd57655cc571d5b756d15af56815975655590563958d5625588561558455ed57a55d557155c156e55ad5615559554553554354d152b))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5dbd76b5d9d7585d5574f5d3174a5d217405ced7365cd17335cb572c5cad72a5c9d7255c7971d5c6d7195c5d7145c4d70d5c3170b5c297065bfd6fb5bd96f35bc96f05bbd6ee5ba16e15b6d6d75b516cf5b356c95b016bb5acd6a45a7569a5a6568f5a356895a1568359ed67a599965e else 0x605181360498106035808601d80360058005ff17fa5fe57f75fd97f15fb17eb5fa17e55f8d7e05f7d7da5f657d75f517d25f457d05f3d7cc5f257c85f117c25f057b55ec97ae5eb57a85e957a25e7d79d5e697985e5d7945e457905e297895e1d7865e1577f5df577b5ddd7765dd1773) else (if page < 23 then 0x63d98ef63798dd63698d263418cf63358cc62cd8a762958a362858a0627989d627189962618976251891623988d623188862198856211883620187c61e187661d186f61ad86a619d8666191863618185d617185a6155853613584c611d846610984160f983d60e983760b982d60ad81d else (if page < 24 then 0x6945a4e6915a4268f9a3d68f1a3768d9a2a6881a1c6861a176859a0967d99f567c99ec67a19e767919e367799d767259c4670d9c166ed9b766d19a26669996664998f661998365e997365ad964658995d653d94364f593964dd93264c192d64ad9286491916644990c642d90564058fa else 0x6cd9b356cc5b306cbdb286c9db266c95b236c81b196c51b106c31b0a6c1db066bedaf46bc1aee6badae86b9dae26b7dad66b55ad26b45acf6b19ac16b01abf6ae9ab96addab56ac9aaf6ab5aab6aa5aa86a9daa46a89aa16a81a9f6a3da8569d1a6e69b1a6b6995a5d6965a556951a53))) else (if page < 27 then (if page < 26 then 0x70a9c29709dc257085c1f7079c1d7071c1b7069c19704dc097021c067015c04700dc027001bf76fd9bf36fbdbed6fadbe86f99be06f79bdd6f61bd76f31bcb6f1dbab6ea9ba76e71b936e19b846e05b806dfdb7c6d89b616d7db5e6d6db566d55b546d4db436d05b3c6ce9b396ce1b37 else 0x74b9d2d74b1d26748dd217475d1c744dd0a7425d0873e9cf973ddceb73a5ce47389ce17381cdd736dcda7351cd37345cc17301cb472b9cac729dca47285c9f7279c9b7261c8f722dc857209c7f71e9c6a7185c5d7145c467111c437105c4070f5c3c70edc3a70e1c2f70b9c2d70b1c2b) else (if page < 28 then 0x78b5e2b78a1e277899e257891e207871e1b7861e157851e13783de0e7825e057801dff77e9df677c1def778dde27785dd1773ddcd76d1daf76b9dac769dda57685d9a7655d8a75fdd7a75e5d7875d1d667595d637589d5f7575d53753dd477519d3d74e5d3874ddd3574d1d3174c1d2f else (if page < 29 then 0x7c15f027be9ef97bd1eeb7ba5ee87b8dee17b81edf7b6decf7b39ecb7b11ec37b09ec17b01ebc7aedeb97ad9eb27ac5eaf7ab1eab7a95e9d7a71e9a7a65e947a49e917a3de887a1de847a01e7c79d5e7279c5e6e79b5e6c79a5e687989e57794de517935e4c7925e477919e3c78e1e33 else 0x803a00b8026008801a005800dffe7ff5fe67f85fdd7f69fd97f4dfce7f35fcc7f1dfb37ec5fb07eb5fa97e99fa47e81f9e7e5df957e49f917e2df8a7e21f877e15f7b7dd5f747db9f6d7db1f6a7d95f5f7d6df587d51f537d29f497d19f377cd1f337cc9f1f7c79f157c4df127c41f0c)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x85ae163857615a854214d850613a84ce13284ba126847611c845a10b841a10484020fd83ea0f283c60ee83b20e9839e0e6836e0d8835e0d3833e0b982aa0a1827a09a822a089821a08381fa07b81ea06f81ba06c81ae065814604d813204980fa03a80c202c80a6027809a0228082016 else 0x8a4e2908a122838a0227789da27589d227389ca26d89b2266898a261894e250893a23188ae224888e21d885a20e87ea1f187b21eb87a61e8877a1db875e1d6874a1cc87221c787161c387061ba86e61b686d21b386c61b086b61ab869219f867a18d85f217b85ea17585d217285c616c) else (if page < 33 then 0x919e461916e458915e4569156454914244e9132448911a43e90f643c90ee43a90de42e90b64288ff23f78fce3e78f823da8f0a3bf8ebe3a68e6e3938e4a38f8e1237c8dda3708dba36b8da63678d9a3658d923638d463408cca3308ca23018b522d18b322c98b162bb8aea2a88a7629b else (if page < 34 then 0x99626559952653991e642990263e98f663b98ea63998e263798da63498ca62b988e61b983e60e98065fa97e65f897be5b496c65939622585960257a95c256f95ae56a959e564958e562958654c952a545951253b94e653694b6516943650293c24ee93464c092d649c925e47e91d246a else 0x9cfa73d9cf273b9cea7379cda7359c927229c6e7149bfe6ec9bae6e79b866df9b5a6d29b2e6c89b126c29b066c09afa6bc9aee6ba9ae66b79ada6b29ac26a89a9669d9a726999a5268f9a2e6859a1268199ee67a99e667899de67399c266f99ba66d99b26679992662998665e9976659))) else (if page < 37 then (if page < 36 then 0xa93aa4da8fea3ca8e2a35a8a2a25a87aa1ba84ea02a78a9d8a75e9cba71a9c0a6e6999a626985a5d694fa51e940a4328faa3da8eca3aa8c3a2a6894a1fe877a1b285fa0da830a0aa828a08681da052809a0227ff9fba7e99f867e09f667d79f427a59e6277d9d567539d3a7439d0a741 else 0xae4ab8fae32b88ae0ab79ade2b73adcab71adc2b6bad9eb65ad8eb60ad7eb5aad5eb56ad56b53ad46b4fad36b47ad16b40acfeb3eacf6b3caceeb39ace2b37accab30acbab1dac6eb18ac5ab12ac22b00abfeafcabeeacbab16abeaae2ab7aab2aa1aa46a90aa3ea8eaa0aa74a9a6a5e) else (if page < 38 then 0xb466d13b432d08b416d03b3f2cf9b3dacf5b3d2cf1b3b6ce6b38eccab306cc0b2becacb252c8bb1c2c6eb19ac65b186c5db15ac55b152c42b102c3eb0f6c31b0c2c2db082c1db03ebf9afbabe8af96be2af72bdaaf4abd1af36bccaf2abc8aeeabb3ae9aba4ae8eba1ae7eb9aae66b93 else (if page < 39 then 0xbc2af02bb8aedfbb62ea9baa2ea7ba96e9fba6ae97ba52e84b9f6e72b9c2e6fb94edf4b7b2dcab71edc1b6bada0b67ed9cb656d90b63ed86b616d84b60ed82b602d7fb5e2d77b5dad6bb57ed5eb572d56b556d52b542d4eb532d46b4ead39b4ded31b4aed27b48ed21b482d1db472d1a else 0x302cc09afc7bf12fc3bf0afc1bf02fbebef6fbcbeeafb9bedefb5becafaebeb6fabbe9afa2be82f9ebe66f97be52f91be3af8cbe2ef8abe1ef85be12f7fbdfaf7bbdd2f73bdcaf6fbdaef69bda2f67bd96f63bd82f54bd0ef1cbc52f0d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2549 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 53, refAt (2496+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2549) : refAt i<12333 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7279, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2549) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7279, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 358532241283819473 356709779367724754 111826863146077322 357266024876940822) (.w4 357406520988116758 108166069244856654 73256308884312782 184581139587736670)) (.seq (.w4 196825262379567502 127863330348401294 89582677991303102 63967106219051890) (.w4 62420024649517086 63404177775462122 356709779367731670 165864187455933558))) (.seq (.seq (.w4 94790089430214598 101685839770489162 357266024876940822 354915458209621782) (.w4 307302665982511277 109705845213826598 128573812713138094 127866014878993294)) (.seq (.w4 127306371965986570 354873066739017058 358532168321797134 90145773734792010) (.w4 89583317755960854 103092480194972354 78604118540486398 100558836011043618)))) (.seq (.seq (.seq (.w4 352064127931582222 356702606976814654 122798520363322506 94791489776986038) (.w4 350517617642776514 259028612295461615 45670915155762174 109705802033466918)) (.seq (.w4 229755665892707674 159395030351548958 205977481190383338 340661818906975390) (.w4 40181852198085582 98449238352269518 62419818755722326 112811841061324522))) (.seq (.seq (.w4 356709779367724754 122804361483848842 331905111858423734 148979334193318222) (.w4 127438725618539506 159389090392115950 154461079549583650 63404177771531370)) (.seq (.w4 114353120010898566 356709779367724218 62419818524907642 109574878829151978) (.seq (.w4 85789507778094826 30473555528197046 109573242397068334 40182028547070074) (.w4 62841210631949374 62419818495412254 63404177754097386 356701039317688790)))))) (.seq (.seq (.seq (.seq (.w4 120260598383060906 114349615272755570 347836617666396542 322545835887496610) (.w4 10912500587895833 492957057221918 189647589402058146 13303285491106402)) (.seq (.w4 289571267173746462 357266025058078262 62982033948872242 120270927944156922) (.w4 358106949396005234 357688074337979966 56929895939417834 112242852270382270))) (.seq (.seq (.w4 215742862498799 10879842625068194 179968426195227642 253546589097230645) (.w4 179932881209331934 251540814552173702 44974735243811782 127438837263703458)) (.seq (.w4 92822779633011698 111115139924823006 339814082426244642 289577443356117834) (.w4 90285055222293858 322503860983897622 127863678330014898 13018623558222206)))) (.seq (.seq (.seq (.w4 122804391762788738 112952737298982838 62982862928807758 112811841061324538) (.w4 347836617390099574 114324929091282842 109847372970270462 108729616256667042)) (.seq (.w4 304768948795017154 52143258806059586 263676669044924942 154467070827111578) (.w4 127724237931489046 59187147159832094 165301220265623554 182889948813398554))) (.seq (.seq (.w4 112248762094520018 350517600676286026 120270481090190031 289011323625213490) (.w4 179515444735184290 92960407670951458 304768948795017922 306738947156411682)) (.seq (.w4 90286537043808802 175573364769496598 154187803465555270 110700095590308758) (.seq (.w4 128152227152075758 319405411421065746 51721029173189014 216082106094166) (.w4 128284095559435714 357266042042132126 127267233217193882 57776228820914966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181200901422124126 153060288630035326 263679361985220150 46239847904125454) (.w4 20337810515502070 52143241583329298 90710892603180482 352064127931057918)) (.seq (.w4 347836617390099574 163336758130714522 165301220361310746 182934247257476666) (.w4 120264081514373153 43843475143989462 329680957623179878 69878171010534462))) (.seq (.seq (.w4 352064127931057918 356709779367724754 148833804836212298 257344782338205418) (.w4 223705984265716854 69877208825531950 352064127931057918 223706134513428202)) (.seq (.w4 176134304610323874 258886616327461814 304768948795017154 347836617390106390) (.w4 154470296364328858 162766815994253910 276450980918529110 122793460778336494)))) (.seq (.seq (.seq (.w4 223146114680425818 55108087691288610 175577385003454682 21885343118200370) (.w4 62841210613598110 163049364674257366 329683147883745574 128712286567862598)) (.seq (.w4 128293106287716266 162766816178546334 276345958129182442 70375224444178) (.w4 162764690089379482 154182963086168358 355578141335002799 158403790760250418))) (.seq (.seq (.w4 247488846895058014 90707619889616554 61441214477305598 128715319019507262) (.w4 329680957433128874 270993918717923654 162766816178540086 46237793885202154)) (.seq (.w4 52143245878697150 114350444283626946 329680957573898098 352062680587768134) (.seq (.w4 356709779367724754 154182632552599114 182891688426540602 261702680540256975) (.w4 127298641230495750 122799744386666034 4574400345866862 128284095716983166)))))) (.seq (.seq (.seq (.seq (.w4 357266042269804190 162766815994253606 127974206207366222 261706107874903158) (.w4 111116909283845206 304768957385214522 347836617390106390 154470296364328858)) (.seq (.w4 162766816005001502 98592856818689770 127724628772718382 36241585038233138) (.w4 272405021686177302 205970540462804534 212293839292058 62841210618977470))) (.seq (.seq (.w4 128284095716991446 357266042269804190 154182958781239842 182891688426540602) (.w4 289435288530918094 64109595191256810 64672623319253362 62982794206714746)) (.seq (.w4 128292964780410618 114351986085668510 13021964149958378 127726080561450330) (.seq (.w4 127865366365144606 270996319631377002 151227106616741430 114358041992040710) (.w4 182891688499814258 68614492855012922 304768948795017154 128284095494170390))))) (.seq (.seq (.seq (.w4 357266042269804190 64111712510912234 13018623659281682 304768948795017038) (.w4 350517329880098582 240168951337229007 122798777967119706 21466369068702414)) (.seq (.w4 62982034037604970 128292964780410618 350510011221091998 30891881105097315) (.w4 223706135474938834 42714263774106494 64531035683884378 69876818253254050))) (.seq (.seq (.w4 112247447773579006 356709779367724754 110271213335809610 352064862416079938) (.w4 127830144515903818 205973061637964162 90710630680566650 128291521446086398)) (.seq (.w4 352064862411630238 345691776489951562 127722940841658350 226098599737369538) (.seq (.w4 75928998136062006 62841210612419606 61435356411273686 128715319019507262) (.w4 75973756074928042 206007752351616273 0 0))))))))
def a0 : List (Nat × Nat) := [(699,958239342003161806650966515865),(1896,11249534942787241060203374943315463982616389369352625403936782),(1787,316946806196435621761014988848),(1832,61313237763526166633527193604834426939),(1278,85406103602466402446991475912544043022),(2538,9408740292082929303596),(1828,4543576702255595455685084234489888),(1247,298121751254092846266786154900644631535660),(1963,190085828273983641670039745389249453539491751198457872),(1299,60452637169658953254633516),(1715,283148994802530517684979268072865265885215),(152,281787865334836852148495840090519620648993),(1238,298121751355522225445594439313626505773089),(539,239472526138144320157193872872022596406919491943235616),(1463,1716601551759858563552330248202046998619526157703944830982)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319975418063427293 127729043992547690 36952444978931282 62841210618971982) (.w4 304768965975410726 127299031839607870 37506783317656510 353602941682784870)) (.seq (.w4 352064862416080434 356701039092633930 128715048232092894 264059841355786154) (.w4 88042236202524990 252555714317978898 64110803147887886 75648407988544866))) (.seq (.seq (.w4 304768948795017674 98588584230849050 7951842069646882 111819836805414914) (.w4 128709185810146434 350517329880091714 120261148313818383 75929002676524302)) (.seq (.w4 71513395501670 112242049270481854 110411925053834962 155736775032114282) (.w4 128715048232092894 127694878608009130 76213020271253178 329963854289248294)))) (.seq (.seq (.seq (.w4 127303288127687410 62982794215884622 63122694200952570 357266042269802966) (.w4 110411924825117038 155736775032113666 303368638329628394 127722532956480414)) (.seq (.w4 316029700359263718 74270764505702 324618664182219370 43850518774219746) (.w4 62982119896845306 61435339187357434 128715319019507262 110271213173417898))) (.seq (.seq (.w4 111818711297493986 174308132037272706 59330696565335786 127835616029122574) (.w4 353606837477120214 94931321011113306 90990533811177258 90708680953107290)) (.seq (.w4 304768948795017154 347836617390106390 182899269012105114 107034225146137686) (.seq (.w4 355717593646868202 108861888489788242 169942087000198634 269169249235703038) (.w4 352064127930533614 182899251769576566 39902344374063434 128705943105900094)))))) (.seq (.seq (.seq (.seq (.w4 319376760975468458 212349668891766 236968324467064834 189082385517324193) (.w4 168116047544654414 162623385463890454 352060146557198842 347836617390099574)) (.seq (.w4 182899269012105114 316840591377108054 305057832712735030 326310671059848194) (.w4 125330055749112738 171212924920729122 236936692140805682 49478940511381334))) (.seq (.seq (.w4 75649133889129538 62841210617792310 62419333158995738 63404177771529962) (.w4 61435339231404502 182899269012105114 40466780386955630 347836617495219378)) (.seq (.w4 203299048544511722 252134609974135806 153060537986651166 69884128221272982) (.w4 352064127931057918 111123132975091262 45952209434775098 634579314081802)))) (.seq (.seq (.seq (.w4 357167257925387578 13444100378529185 45961688607954198 127304778464690186) (.w4 62982158649725990 61435339187357434 40465393179371418 352058737940958314)) (.seq (.w4 128715246011223602 128287540059383722 122763500445836958 112664029490518846) (.w4 185282314565655138 497608610615878 52144826646724626 62982863107855106))) (.seq (.seq (.w4 356701039273641722 111117828699262538 128287540059374718 128149753211201182) (.w4 171253035900282710 120260594160045473 164593903777421922 633333883408626)) (.seq (.w4 69877754302241358 352064127931057918 111117828698736338 354451266520024190) (.seq (.w4 128287540059383638 171208668678792862 52189120756518474 127719526424317273) (.w4 13448030412939790 62982553741632274 356701039273641722 128149753211192446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128293037630105366 128705947195483806 315931173753661354 311952264387825197) (.w4 156149546865993406 205130805782449498 315888584766327434 69878931228267078)) (.seq (.w4 61441214477305598 40465393112524698 128144234401963542 114360022198980146) (.w4 112108024606167898 128709657974869538 127690218776373162 205135732034836458))) (.seq (.seq (.w4 62982158560724786 112811841061324538 356709779367724754 350510599879593546) (.w4 239325402512922603 215402473327624574 9499782712853570 229191371354473754)) (.seq (.w4 356780936339958 262412780398651302 127298649689892030 111819836635547010) (.w4 354310537754650458 110273141549892734 347836617390106390 182899269012105114)))) (.seq (.seq (.seq (.w4 191336516485483606 45109717273611262 112521256229997518 53272964255647390) (.w4 355191671561246 56515303873643898 243554111344543294 106470643927292954)) (.seq (.w4 112241589438187262 89867614551475922 352064127930533614 40189510220714186) (.w4 45679930102449338 72097517340094 128709752537161030 350510105957836714))) (.seq (.seq (.w4 164738253126541691 263671686623732090 174307285638251706 347836617390099542) (.w4 174349466594518938 151364394978974697 327288441666735670 162625550233313462)) (.seq (.w4 304768957385214522 347836617390106390 350512034236278682 109851448788426055) (.seq (.w4 51300607771083790 53692986092360794 272821010654235646 43280022517390070) (.w4 112521050118882002 252977351210769586 51722756002356570 111816413402826002)))))) (.seq (.seq (.seq (.seq (.w4 336301219939160490 40181852476087050 110272437209735318 62983275265200338) (.w4 112811841061324538 347836617390099574 182899269012105114 182934247351456602)) (.seq (.w4 248479760241205017 175155975433946258 270146826561848702 327858040188767802) (.w4 263677265862922566 61435356411269978 128715319019507262 89020362451167146))) (.seq (.seq (.w4 210194761049902126 350086132322996962 350233445407853694 52989410309380682) (.w4 109853342804943590 243976379832795150 175155790992842170 43559762578578910)) (.seq (.w4 128144865585857646 106470643994534998 63264312130340606 112811841061324546) (.w4 347836617390099574 47785099945905738 174304854768554310 343161143104448410)))) (.seq (.seq (.seq (.w4 49477471587603314 217335377204675798 127725028185148454 55100425469758590) (.w4 272400730902698270 41730321062633026 216146547508306 260161148060240894)) (.seq (.w4 89584756668699370 304768948795018194 61435339008583446 260860325589356846) (.w4 128709752462968142 347836617665095594 270712227990447850 112662040960243478))) (.seq (.seq (.w4 304768948795017810 174304854768559894 111401682858616730 347836617373715874) (.w4 207985520365866570 21895324535688369 179520916455230810 96899687084395346)) (.seq (.w4 111965972796868350 111396473212178802 128715048232092894 111113705523455914) (.seq (.w4 338121817930800374 155730779070867222 356704483598601782 348962271677753066) (.w4 127304611108424882 127720273589243442 207981169395312314 0))))))))
def a1 : List (Nat × Nat) := [(2512,95792573367292987111236370133097404380102329473671184),(1683,913638439304874315065265438806),(2244,2442210664014167263836134692094505628264136721),(1530,19084375565664355329735824128910538934712260996887125481062404),(1238,7379472310749383688236),(1853,8043681230628422484012),(351,37220960057516474090346263261401964620),(1244,58490088722342557878829492249559629868),(1477,19391686987941635429644065249828798464264204562426566329507968929150947914154418833001738393274555917474791145477)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 51863579276284641 216146530336770 258894575172003210 62982158574755218) (.w4 154742743483746042 352063097225417030 111113756856879618 48347233765754190)) (.seq (.w4 43843475313857370 357266042261540414 79007190853354 127438841830769506) (.w4 117737318074748450 114360026177408562 120270459595851634 304768948795017118))) (.seq (.seq (.w4 347836617390106390 174304854768553070 55102637501779030 350517600676286026) (.w4 80215075235675 30895368548326266 90706993054810514 112810397727000318)) (.seq (.w4 128715048232093394 270997994653558698 356704483598601782 350511347199053370) (.w4 114356036258271451 127300728568086934 127722382553457994 122799804572963034)))) (.seq (.seq (.seq (.w4 63266846206264542 62982158580516610 111958547023726330 90153105404662130) (.w4 47783768219389498 347836617665613386 174304854768557302 127830170285713306)) (.seq (.w4 323345043175315670 179520916455230810 96899687084395346 304768948795017154) (.w4 270994829263439570 260860845318285078 356704483598601782 128283558632557662))) (.seq (.seq (.w4 350517617643300510 322647265621082731 21747839685041690 128284095429938594) (.w4 111123149950887582 48347233775197430 352058738020782938 38530209630324302)) (.seq (.w4 250311490747305137 179518154791259482 55954002975067554 289153469955245598) (.seq (.w4 266635106894283846 353263509243334 45950792095694862 175149198017758494) (.w4 62841210638764626 154744285150388694 128144234401963542 128705891345827198)))))) (.seq (.seq (.seq (.seq (.w4 260867549797754794 356704483598601782 271839979028195050 271695059193627246) (.w4 59469906140792118 3588954165675458 216146690244622 258894574958478482)) (.seq (.w4 248473738888158610 128146828376999102 128284095716984190 111967574881019550) (.w4 48347233567314222 260860325875487578 223712960245699443 127307849441675130))) (.seq (.seq (.w4 43841091464924578 62982158574750814 128706308138010362 90150631354607530) (.w4 114359485109968118 39902988620727422 128011489843809854 350517600505890142)) (.seq (.w4 33571249063494903 128149444202139210 128283455545476206 255939250053293726) (.w4 78819285703931 249183370373694318 108727700785538818 357266041994808454)))) (.seq (.seq (.seq (.w4 260860325587783982 120261487369586094 111957906896266594 128011489557024314) (.w4 347836617495217502 44724682053330842 13027303843368493 247493103237271958)) (.seq (.w4 336718110981295650 128149753213553154 96903105856603262 304768948795017746) (.w4 128715048232101654 48347233627088810 350514675803034458 55810675614454643))) (.seq (.seq (.w4 349953516832359990 352056061971336370 128715048232093394 128145389524559786) (.w4 163186593311958734 152637706713895438 260860325587783982 163052590132953090)) (.seq (.w4 40508098031194994 274236636305493553 49611521677397538 55806084355007842) (.seq (.w4 59462823867391410 258888042201415694 163049038271028702 111117592294789662) (.w4 48344785510669558 128709752522215726 62982158547494826 128292964780410618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61477794987452062 250451017053707369 127411269019177262 200627433720185698) (.w4 117730656470370162 258887054371264782 45671043695842690 183175276375639706)) (.seq (.w4 62841210635093918 356701009030226390 111818690043776574 329680416286645782) (.w4 120264094695231814 34414062375642858 127307085021777454 62841210632995390))) (.seq (.seq (.w4 329679441345192406 350510127428342086 13446342457862059 218215015555072006) (.w4 62982794263987606 347836617616721658 270993021082085274 329680957406252610)) (.seq (.w4 350510625644548422 201365141666432407 89444250944605737 117730656444026438) (.w4 13446466917570634 21606500891296158 184721301448887318 262411341313416942)))) (.seq (.seq (.seq (.w4 201332560101579810 4715945000502678 283667310819475458 99996719281145582) (.w4 356701009030220934 111818707223645758 106752775885359818 155595354424677754)) (.seq (.w4 128149753191140698 90566448629484606 352064127931057918 89412147384488194) (.w4 58620756715965490 44403122289449034 4295815586057214 109705024699826294))) (.seq (.seq (.w4 206250800072561138 248480048188824866 62982759843694318 112945277105276666) (.w4 347836617665087158 111818707002395618 128431228174928586 155595354441189074)) (.seq (.w4 36567259335698198 200625174480358957 13444332230088390 46239152085206014) (.seq (.w4 211125612780734 201330631714342566 92965767599297054 128293106286790594) (.w4 106752775898343070 155595354424677754 128149753191140698 90566448629484606)))))) (.seq (.seq (.seq (.seq (.w4 352064127931057918 180891514815451394 111395077275978718 211254464287866) (.w4 163049085670464702 90709986581090850 112951135215355646 347836617665087158)) (.seq (.w4 90848804057582562 128431228174929002 155595354441189074 153238637182265110) (.w4 127721248546819617 43849977742691746 63267129734401118 62841210632996610))) (.seq (.seq (.w4 60450198287753686 165729007669553050 128425945358600710 319377203357091538) (.w4 161040364671016926 38356332405793022 351845921523058 283664665099313654)) (.seq (.w4 48906283682170522 356701008982248582 111819299929132606 155595354441195030) (.seq (.w4 175824965027571478 163190093701782514 60450193807581054 120270798930782106) (.w4 352058737940958314 191897375743709443 193765317259629954 361943584810845))))) (.seq (.seq (.seq (.w4 127297142149685674 328553004460353402 55106215085542818 97182626728709250) (.w4 270992789356743786 62841210635096390 61435833152643542 347836617665087158)) (.seq (.w4 90328979880087098 154461238199263637 151508890809733718 17662561393877399) (.w4 127867277521920262 62982120123342742 154470137614501626 151508890809733718))) (.seq (.seq (.w4 128293106512235938 59431742355089054 55107804268527622 306742069653343370) (.w4 171458821555294754 238209041805413398 127299036213874222 122799323470041962)) (.seq (.w4 300263433588515222 62841210618972062 356701009252917718 154463304361643582) (.seq (.w4 36636096057385658 127582126215332626 272679899513425442 227506039033103290) (.w4 66924023717629490 211917426 0 0))))))))
def a2 : List (Nat × Nat) := [(1854,23202765913204505059320047610734826713659526938686),(436,900814491057979436),(347,86070109185024456375727190871162585132),(2015,279064775064027366325108888292713868886060),(1376,21269615541715956408556865022670921742),(641,34065524299798959438018796561371463697),(2149,539780245135348506852803985439),(1251,539780245135348506852803985467),(2133,1440705212207184830249444430107292209700754752439973150737),(1616,6526916665782640225822269665243101164094431809931134097824147221319524043345631608849)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75648493999428949 352064127931057918 356701008982249026 109849280034836030) (.w4 239609397731501802 34977159421824546 13441493442044622 62982334795812258)) (.seq (.w4 60457495393142522 151514521345664922 350508589621775070 78745848202041667) (.w4 207378808777672910 272542035467635806 70300933157619506 56648026676860246))) (.seq (.seq (.w4 122797360686370346 34270615649189894 55107804136539046 109852552594925366) (.w4 312794121207750998 69878471577244074 63122694200953666 112943709277981830)) (.seq (.w4 220468945677518518 203860152463854074 62841210608356322 128283520191373782) (.w4 165160156643796638 151508890809729078 300309312478318134 122797360774450721)))) (.seq (.seq (.seq (.w4 34411318809666030 62982295999679530 128433702268765946 125298493223143122) (.w4 117735252264293666 69317115058003766 75648378014471826 63967106219050946)) (.seq (.w4 66359626340698166 352064127930795766 61435833148706366 107877335770927718) (.w4 205518122851306122 33569793016010358 62983077802610210 128433702268765946))) (.seq (.seq (.w4 301857424868443858 45283624773158149 327432709754392109 304768965975411378) (.w4 350517458919821930 127866182377707843 62983077713871270 128292964780410618)) (.seq (.w4 350508589621782174 70304549640380803 86770864754887450 190351355270598178) (.seq (.w4 318701723979293058 45670695917656386 111120169123774598 306746519488111866) (.w4 63545916049658454 60448626121443082 203861922051592810 62841210608356322)))))) (.seq (.seq (.seq (.seq (.w4 42577714087666134 347836617416969782 127552513534928794 234687490675906970) (.w4 36381592263398014 26390003614548986 284081942724682094 181903227645403862)) (.seq (.w4 161782671490227534 257480611734162994 333058657350653218 97745237307494826) (.w4 112803031858743986 89867614438362690 107037081212356334 304768948795016994))) (.seq (.seq (.w4 356709779367724218 56648438980870278 151226342118719490 350517458728849614) (.w4 258471443377463683 165587728999979634 62982120116658898 62278243498919674)) (.seq (.w4 122800891172037078 336292230615074054 352059446499020346 356701009044243642) (.w4 301857425090088510 127866336883183141 192184928271673198 313638546136304746)))) (.seq (.seq (.seq (.w4 62278243498919838 64249929946696838 151513207024715518 45250849917961374) (.w4 128151745971946770 42583834229149898 128293106286792246 350515925425268382)) (.seq (.w4 70304549712470739 30192080464192730 278450836574112814 67069271084696918) (.w4 159395369705998986 301815441752920490 45671043737783714 300270864160194562))) (.seq (.seq (.w4 62841210613599002 112803006088152926 165720237284068930 89867614493150778) (.w4 352064127930533614 128002045027750090 356709779367725574 48069541618231018)) (.seq (.w4 163053741375029302 151364468233409054 60449506589348050 90328898283186074) (.seq (.w4 127301625961579841 221407946278214 111817401280693338 62983077847440374) (.w4 128433702268765946 151367079350175442 356709779367724218 251895616541106702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 286472182060486193 333065567775428130 304768948795018010 128143358020364054) (.w4 350511755036922394 54959310069339007 42574935021134682 122759471593886234)) (.seq (.w4 34977167953042034 68610721752875982 352064127931057918 350517600667504190) (.w4 172619402360947803 64671210374895690 312794120935247394 149679676985772766))) (.seq (.seq (.w4 106753944166928538 62982033994483446 62278243498919674 112945277149323734) (.w4 347836617665087158 61435832909894246 152112737258769978 218359841789251117)) (.seq (.w4 76496741491346526 62559727083128622 62841210632996966 60450198287753686) (.w4 165729007669553050 61435832915921446 238201945466054378 127861054027927086)))) (.seq (.seq (.seq (.w4 149678203875041234 175574872475112034 39480226435371190 71625059008526) (.w4 59468622076386330 68617267251970630 62419818480731902 128152227292055274)) (.seq (.w4 128283520004328510 154464369521796766 152071905055937110 114353833106676726) (.w4 152112737268075014 165192596265703069 54959382974897713 42577709715624682))) (.seq (.seq (.w4 154464369245883530 114349640970473767 65798446140953174 352064127931057918) (.w4 128433844042796606 350510080178849490 329683740678725095 68611671131230818)) (.seq (.w4 62841210613599002 304768931614624250 48069524380559082 151371387304748978) (.seq (.w4 263955004138528918 14145348420042818 346856888201841842 65796650678946878) (.w4 352064127931057918 350517329880091994 109708095804055015 125335497380923622)))))) (.seq (.seq (.seq (.seq (.w4 190771042329627670 4716099787760138 269302504912125954 308989226796917262) (.w4 165158932259079290 127585802538263042 20196888407510574 89582763591402446)) (.seq (.w4 304768948795017038 151505781087348502 60450116678517946 350517329880098714) (.w4 6971090714133055 45106496310944270 308989226712373542 151507395888612474))) (.seq (.seq (.w4 10344349315178646 151371902542218514 120271069450539210 347836617373192778) (.w4 283798826942894907 117737648826292678 14285819617805342 165161247352365422)) (.seq (.w4 180362850347060194 20759971429548302 41024992888291434 164734551059006610) (.seq (.w4 304768948795017038 293509906837867654 52425859121620610 20204563395053130) (.w4 356701009065873614 120264068921495102 350510080183706114 301952498393710699))))) (.seq (.seq (.seq (.w4 152352976186310930 14290754235073802 120260297867071026 10344379379945682) (.w4 72097511048234 151227050493943750 347836617665087158 59467027335974434)) (.seq (.w4 151230177438138374 301078112719147214 53694944581986122 178251959711761562) (.w4 170371124209979622 304768948795017038 61435832929822486 56647983774508674))) (.seq (.seq (.w4 45673217122831538 347836617372534454 174417152264447898 79870906303194058) (.w4 15840653402771686 65941129266139742 301676374833437430 173469754209935902)) (.seq (.w4 64536356844539154 127865701256464330 73115042962147150 61435832929814714) (.seq (.w4 346848839552667858 62419818524907642 107886028968888042 45670459594702882) (.w4 151363785320497154 5303 0 0))))))))
def a3 : List (Nat × Nat) := [(321,7139962816313299977155189835816977),(1352,91057006339023951665632365826723258508),(641,4056907810490194858740641687633937),(1789,272254474879924006591998046407330858631174),(1080,272254474514793585355609334962728584052742),(1173,120901474224457681883766924),(1097,2576175535807002435719377201659933),(1692,40047192336948536007719827585635688586),(143,4056907820163335405097005430988844),(26,4056912775853682407800975328346156),(1266,316951038064070127714845696062),(1325,82284870548801780432904220079191782598134795816667400547764371484)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356701009065874613 350510002870357566 238235984237991095 350652389456157797) (.w4 293512651252505570 251184666218922210 89445676873753705 52287324969699574)) (.seq (.w4 192888658712528454 64530485710624074 40325935527428530 62982034019650630) (.w4 62278243474802426 304768965975410846 61435832929822486 356709779367724218))) (.seq (.seq (.w4 15414047170045570 191800708974708298 226236901991711153 293512647085984262) (.w4 347836617389180090 45670584148495354 356703061970717750 353893792622220619)) (.seq (.w4 41448786010639910 152215524419896902 191760026984318074 70305644784584222) (.w4 62841210609800374 61435832929814558 110274550515696826 304768931614624250)))) (.seq (.seq (.seq (.w4 72097511057174 151227050493943750 347836617665087158 236620596676725750) (.w4 98449766611092214 127867277564382766 353888239424053630 62841210613598030)) (.seq (.w4 293509906837866526 62278243498924154 70160930365448662 110278407179798314) (.w4 258474470417606378 127724027462882190 67063455765307574 356709779367733014))) (.seq (.seq (.w4 346856497346973906 17813008841149502 55108452795096242 64536772385546390) (.w4 255095380026925438 62841210613600754 304768940204820318 214505853489358)) (.seq (.w4 493773230638218 293512647144047762 127726540033695926 186552568114512378) (.seq (.w4 347836617389179454 128426323554150298 161682886692112082 114358415611207529) (.w4 161646366504976998 66359643521091522 151513207024453366 40884246913421926)))))) (.seq (.seq (.seq (.seq (.w4 41165730412696582 294642889167019062 17807190181613106 20201522711561422) (.w4 356709779367724726 61435832927463042 114323017830835990 294637228324627158)) (.seq (.w4 17807190181613106 3735236573988046 20204563395051654 151224306110637846) (.w4 60450116678521038 127307673348548506 72136228556276287 40326730096385242))) (.seq (.seq (.w4 112804393462865546 299985858448000186 286189684760584342 151363785168323554) (.w4 128293106286792906 285450925765633694 211125857354082 259880901256480422)) (.seq (.w4 112806296016982246 45673938791892154 151227050741661698 60447818588820426) (.seq (.w4 350933727063212387 65938857008236742 32168332312254618 56507697257188902) (.w4 89584056587329414 66781855986158026 42576532716980254 62419818524907642))))) (.seq (.seq (.seq (.w4 112952578549679850 32308211011227186 151371902542218826 43845167202242762) (.w4 13021887778718690 127297438334389522 122804073721178010 32131263774392894)) (.seq (.w4 299140879449922902 112805737681323590 56647825031373134 45670704431962398) (.w4 151364236292063234 122794796590895306 128283519919784510 252945093064730270))) (.seq (.seq (.w4 52284795158729970 239748126155669510 66783831875066402 62700576197379822) (.w4 165729136682927858 127861346155832962 72020432462158 20199576970534854)) (.seq (.w4 356701009065873614 3733428563283518 83111737300723434 111117622487062207) (.seq (.w4 204847312000589106 110976150325105906 117734839877043470 12455665016311130) (.w4 62841210631951306 43841027178176982 286189684760577182 60451366331941858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128425305327347610 122802613431895762 128286105707151934 32131263774402206) (.w4 56506378702226130 112945277019168646 152212217340568078 165580938740275091)) (.seq (.w4 112097776856531254 127727239994476858 212304182714768430 164600178685840730) (.w4 259876803954283034 99996079358150794 62419818480731902 128433702268765930))) (.seq (.seq (.w4 110278407112951506 151513353035910282 32308211011227186 286189684770800914) (.w4 151363785168323554 128293106286792906 350506828684142238 114350439838941291)) (.seq (.w4 286189684760576106 127297674659562466 60448050617192650 20241629082232730) (.w4 293511324059770529 151513267133287562 218852376608839 151223824997351426)))) (.seq (.seq (.seq (.w4 183208472451158222 287178167175676569 107741460319376686 110267893239194126) (.w4 55943453610184914 287179425711195234 5277984400802922 40743526501646338)) (.seq (.w4 254111261430062514 194152564503020802 60448050617062486 2330224054701046) (.w4 151504337896279102 7107447196787555 5562466026593282 246642755442115562))) (.seq (.seq (.w4 35683273609908386 10767154469339886 774058338353318 58203178598859910) (.w4 278028285022772278 151228356187329258 107736392064114838 110267893239194126)) (.seq (.w4 109850233206801530 48070151520756578 40751249088650294 45670712983224326) (.seq (.w4 2330224054707042 114350439880917394 151225796485777106 112943133906112718) (.w4 347836617665087158 252941918770498578 59187860063589498 70375224575274)))))) (.seq (.seq (.seq (.seq (.w4 151367783711048982 218748988379827338 213009936133458314 62420475593037190) (.w4 62982794215884522 112811841061324538 128293106286791818 61435832916321950)) (.seq (.w4 300694810603529962 73396517938858086 108724771432498958 218750418874075882) (.w4 238912682136244666 91411998875782126 272261462330640174 218076660807994378))) (.seq (.seq (.w4 122801741654462906 272261462350959206 76497325458267182 238905479308445486) (.w4 48064904161993058 112945749324137022 61435832927463042 62982034268425350)) (.seq (.w4 62418985256945402 347843446614722282 212529162987242 314342555448581142) (.seq (.w4 127723164121629638 300692934781507998 156996080843691942 272266972762671230) (.w4 108722709833910822 62420522853139006 62983077683726058 128292964780410618))))) (.seq (.seq (.seq (.w4 61435833156970142 110278407346655438 275776492504327914 48098301526999846) (.w4 75650284870502485 352064127931057918 128423574571911910 350510080178849490)) (.seq (.w4 255235980255467431 37506542821645386 127723164098434102 356702516539623862) (.w4 61440063487414482 238946028028367054 254813011851289101 255267238882902854))) (.seq (.seq (.w4 187817668200697105 70512660521686 62982033964342358 128292964780410618) (.w4 346851459541575326 151365043728092222 236273755465908798 117730579088217305)) (.seq (.w4 313777720278718554 69878170870023210 352064127931057918 128433844042796606) (.seq (.w4 128707798530852562 175404891663303230 120261049264963646 114360009188248850) (.w4 163414630 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1692,4888573283318913086878210619318410),(1784,47134855216328605042239046339263104582563588636680),(126,2596462903819644965097405283786799),(88,4543574225770463580213372334112799),(1455,1109252612770403671234237931673),(17,174245675325537974915944483139007369322502),(1301,874024358047742129224049737734),(2040,212285355473318953319643392511507417506488105459608056375550287886),(2264,32155533900765847006745087159141861568257089314833),(1803,13023973341918210564173),(2136,958238436858418183908961353873),(143,7379472318443884707884),(341,41210611446032834008440320433190346777),(1513,33234270024615898244798396451212607532),(1697,18270900421943435596526007932120487704311185637408),(1813,10425468054536151038936450268094511),(1678,1226125153811785123116890156170351470826840853764056121376),(2513,25913102102300873402231510602008942138747188149302979075604512),(1246,28300893991375897043244082688301868571657627865758726023771953789279517386031610192819607169958887435)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165442164080448377 70989410278422 127727429258520390 62982158551554618) (.w4 128433702268765946 347836617372537042 128707798530860954 20200448873536934)) (.seq (.w4 127867298979061910 2190653658081002 219342968453923066 62982158551557962) (.w4 128433702268765946 347836617372534482 128707798530860954 283771185738875454))) (.seq (.seq (.w4 268176403043386870 494314483418162 5277812579827734 114350440089059466) (.w4 112811712047948174 152915183216699290 322080175421821179 53700011757112366)) (.seq (.w4 45671043729786114 272115936024265770 152919057385200658 261845995053587054) (.w4 327573713268310942 62278243637728870 100558853191437170 352064127931582222)))) (.seq (.seq (.seq (.w4 42577713879387270 165729278456958526 151365043728093802 110278407161847958) (.w4 127863931642252874 117699016744307730 14848253952075594 104360749791648390)) (.seq (.w4 160658498102039970 62422992551743950 99996753644160746 352064127931057918) (.w4 98169460070747710 111820790016052802 128707798530853518 96727786654597694))) (.seq (.seq (.w4 111959985672883022 20344308957125394 70375188402782 4714854321953770) (.w4 14848464591199506 304768948795017922 42577705310955286 128426885963261850)) (.seq (.w4 111824084301457026 293508648433813202 347836617370439202 159528976375981802) (.seq (.w4 127863192969349994 64530116349853834 99999931958235786 304768948795018098) (.w4 61435832916190998 128707798530853518 20307330477654590 250724434657347222)))))) (.seq (.seq (.seq (.seq (.w4 351042133029364302 70720594450646294 120266697146310970 192603176571969194) (.w4 165444569065786858 1900495345357338 101403948161241226 112803031858744106)) (.seq (.w4 347836617372537034 165582716823349146 62278243498922410 293512651306507686) (.w4 319828731975240774 183035604133940782 98167582941843922 128707063864429198))) (.seq (.seq (.w4 166705429829714494 127863373600724386 304768948795017318 169488707357058838) (.w4 251290455610165198 306745411223617602 347836617396786258 165581067542669210)) (.seq (.w4 62278243498922410 91415220053412934 101827470567740834 128425953961118570) (.w4 95072075442095826 62983172205258370 128715177245476602 117695099734131262)))) (.seq (.seq (.seq (.w4 108016466924607126 159528986139102278 127863192969349994 62983172195682802) (.w4 62278243505211130 347836617660768726 95073028935979626 91412488366526026)) (.seq (.w4 346849414924539298 4823634073160766 4895251353903694 160519354027812073) (.w4 75648519627281618 62841210644531138 63404177775463090 69280742088970666))) (.seq (.seq (.w4 88885871042693326 87614809694608898 4859328349542310 91414073297144902) (.w4 107878186256241282 62983172167632998 63546044836284154 165729136682927882)) (.seq (.w4 20199757418009194 110278407130517058 194896933907403178 67907932190215513) (.seq (.w4 352064127931057918 43422674590082794 110549552683098930 312791294912694290) (.w4 159108783761330558 203860152463854074 62841210608356414 226661004531671510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1909523432150318 293516233357206030 268456774211275882 107035475168789690) (.w4 128283451258372478 120227227768268446 6826152842041270 275775132359658590)) (.seq (.w4 252139562182452950 127720535645161850 104362725509500486 226659952055878298) (.w4 1905777924967914 163330830978195982 357833257043820558 40321700875150266))) (.seq (.seq (.w4 62983172185983970 63546044841002746 62559727065696010 42577705310948930) (.w4 165729278456958526 165581583120667242 62278243498922410 267052749588996566)) (.seq (.w4 20200448873532522 350512661245534358 174585393589953467 45671043981319818) (.w4 285348605567508390 127727884271162978 68612259386694262 128283519968544650)))) (.seq (.seq (.seq (.w4 165587200947070622 62278243498922410 293512651306507686 248194445800836206) (.w4 159529089184764350 62841210641651522 61435833152643542 321799756888090242)) (.seq (.w4 194854800005729866 320643892291899602 285912130271413102 72137693149203730) (.w4 201894144226298166 320674264979937502 285348927975268166 82826019852322542))) (.seq (.seq (.w4 112811712047941514 122803004428199834 111959856790050210 75651277157502498) (.w4 100000378683853682 352064127931057918 110278407130517058 20199757626281138)) (.seq (.w4 281974358158059242 13303285667796630 104360255903173630 99996719342228970) (.seq (.w4 96618323776440062 128284129807239006 98169459901146782 312799193273929290) (.w4 157557544565541434 62419818570388066 122804202734552810 321799756870522274)))))) (.seq (.seq (.seq (.seq (.w4 110278407130517058 163052842650150634 33434514664133398 301111741378011742) (.w4 128433702268772706 110278407214141650 61435326267330986 13590124799398094)) (.seq (.w4 320575511041347134 66783217491582821 62700576197379822 53805537060783858) (.w4 258472427113353810 48066879573008754 151367792297050918 13584580125991062))) (.seq (.seq (.w4 64677566884119763 179800248132504542 282814162657944066 318844703362059538) (.w4 248193917244220310 122803279139244582 62841210641651106 42574965100317830)) (.seq (.w4 165729278456958526 111816550945990274 63264312363132118 159108783761458946) (.w4 304768931614624250 194896933718796054 72975877444674453 122799405029461570)))) (.seq (.seq (.seq (.w4 40321700916398107 72976289761660082 128433573255384482 73013518567933650) (.w4 219006833597533 127726711729750598 40324397824416746 114359884717695502)) (.seq (.w4 76915668172217618 62841210644531322 151507825700053462 347836617372537034) (.w4 61435326267336602 194854375058510030 110278407141264014 42618971234438730))) (.seq (.seq (.w4 160377658784552293 4862068490179002 62982381921700882 98175142272370426) (.w4 61435832843570762 194854465082173058 127863497845573658 350517329880089786)) (.seq (.w4 109566709594488971 69323042333722494 79307982199523254 193870792984299722) (.seq (.w4 332495453918792450 69878931151980646 62841210644531562 63546044836284602) (.w4 98169459901138698 87611987852071338 73115446916613938 69699310))))))))
def a5 : List (Nat × Nat) := [(1781,28912940171472001798191986705109876753),(631,289611075763747971359667738363271946418625413173592110),(2278,3164365412498774121184823425097757),(2009,7849827371393934807888729411322001),(308,22655896021117219712376083392161006926544863748121),(1384,581892271249138064116905738284),(518,581892271101501061132446138412),(302,581892271876327362623030493228),(34,4766861484862980183962934898450476),(531,67020180116686311167915909208861425920821297000484232470286446473129579849817202268577838)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 350516015570290409 69463324334000207 305333007089207502 101828467099112670) (.w4 87611064404478030 69878931145297442 73396517938858866 356702606711916302)) (.seq (.w4 128425954018400378 165582463557240530 62278243498922410 107881231534465494) (.w4 110278407141264014 42576992224087626 71512438056682 30195980200518618))) (.seq (.seq (.w4 87048805988896298 267053312234032178 293508648433813202 71512580001330) (.w4 30189185774852798 254805542859085023 37507689550512134 14285819290256402)) (.seq (.w4 187958813585640794 322927812885545762 76781660928413162 4863434220050558) (.w4 42576992364071954 194854374853118606 62983172167633426 128292964780410618)))) (.seq (.seq (.seq (.w4 98169021992347294 110278407192907338 151365043583524262 194896933889442366) (.w4 76920311198587309 309553160318160050 95071237957553706 349809862977589882)) (.seq (.w4 103092944061794682 62701297752409854 346856497347102450 128569573392059534) (.w4 89865741929613002 62278243509668926 61576553461129686 347836617665090978))) (.seq (.seq (.w4 61435832843570762 170794289136641770 223991248453045046 103092944024962798) (.w4 62701297752409854 246969804591400690 258895970722193025 26106810789462026)) (.seq (.w4 25832551113097386 24278030742261010 88316663130167486 71716180874955086) (.seq (.w4 66781898941074422 111822662705549514 63122694200960214 67914451834966398) (.w4 62700576401990330 127579016532264690 209492619992304006 62983077704701418)))))) (.seq (.seq (.seq (.seq (.w4 114351998941595386 101827470539694010 122802415885427294 192603077805673614) (.w4 159108783671676486 62420170712222202 127870752315344618 128293106411964118)) (.seq (.w4 128423574571919006 320636225775273682 122794500231594354 127730156601019966) (.w4 9366942526049102 1900495111396446 261849607121076806 223846465177846366))) (.seq (.seq (.w4 127583427340861890 95070804270982870 108722817282278346 62841210644531730) (.w4 346850535932235986 293512651306507686 61154362322390506 110270564611199586)) (.seq (.w4 304768931614624578 194852931795232534 128715048232101786 350508589621772862) (.w4 75369823633051855 76358417806202066 192603872170150286 61574517437828678)))) (.seq (.seq (.seq (.w4 159108783796194446 62841210644531302 62278243509668346 304768965975410726) (.w4 356709779367733014 20199757418009194 110278407130517058 81278280192337642)) (.seq (.w4 87619478286567250 109705836693095286 166714475124559266 185850341040131094) (.w4 103092342768213774 66360820369787066 220468717983172342 335731179052796410))) (.seq (.seq (.w4 38072383409033550 151223661996998678 356701043594955862 127870309756371366) (.w4 96340757466387950 98169459805849358 20199757429286530 62983077670489666)) (.seq (.w4 128292964780410618 182017294463215262 327576187269743450 165721461388545578) (.seq (.w4 269582682602408582 333058657210401914 114349662739957462 327431794764359034) (.w4 63404177771533730 110278407164727914 61435832843570762 304768948795018010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128574310743746326 35079771708006158 357826187506944434 273386396078900002) (.w4 279719681587874850 269582682600178746 114351088374448550 127303086518373938)) (.seq (.w4 63967106219051802 128284121217042486 98169013402412702 61435832843570762) (.w4 63404177771537498 333058657224040918 110278407401182626 38210388109272810))) (.seq (.seq (.w4 151223662038162926 318566827646420091 245799142365924398 109988617141166634) (.w4 114351999159307286 333058657102791802 98170344834010686 61435832843570762)) (.seq (.w4 96337793736713858 62983077672322830 350517458893473530 46240659674014559) (.w4 37928755259835526 125327594818044970 114351999159306374 62983008986924154)))) (.seq (.seq (.seq (.w4 63404177771529978 128707428981481942 111114121929359934 346858284093875450) (.w4 356701030433098814 151268312549887550 122795479453605977 14707482103975186)) (.seq (.w4 69880778011378086 128291521446086398 194861216756344478 346848156499388182) (.w4 301363041070812222 122801947852737534 114354060742041558 127722592911035242))) (.seq (.seq (.w4 104363021819120006 291400871913134502 151507052343135002 327427641531501286) (.w4 165861064968702642 62841210639554394 94790089389056470 128715177143117050)) (.seq (.w4 35680318727979582 128293106350229194 122767168347907742 125329364335665082) (.seq (.w4 76641322829153218 231023772041678382 128285366792561470 98173355423245982) (.w4 96344803077852738 62841210639554394 333058159185562758 35677569745753506)))))) (.seq (.seq (.seq (.seq (.w4 100565828464741930 352064127931582222 110278407227642474 71160387577578) (.w4 107320364474767770 169800263149880154 67065238150123054 120270983554995798)) (.seq (.w4 14288344838639010 108016475445461378 127864623143912198 291400863332639550) (.w4 103092342732820038 63546044805089022 347836617616721674 165864187624105882))) (.seq (.seq (.w4 128423574571911910 194861216771540690 35680318727989014 14849034727302890) (.w4 281129907522602710 241160749518620634 122803146007841170 166707448632516534)) (.seq (.w4 212587040721276082 103802236514146902 111115139750240346 98170344815011066) (.w4 165723454176169546 151507271594747522 69879214600685294 96336728540777330)))) (.seq (.seq (.seq (.w4 62700576198428430 128292964780410610 61435833156970142 206683370915735274) (.w4 62841210609018166 155736066201166294 15833574416295658 495173241343530)) (.seq (.w4 274936891888830950 83114469907571758 279162121970581530 45672628637991038) (.w4 96762926961983622 288868528981868546 13441497620881006 122799765790326862))) (.seq (.seq (.w4 90566555974306290 111115195620854290 111818685579332674 62419818609183766) (.w4 62559727065695978 125329780763726194 328836128782488934 62841210641649994)) (.seq (.w4 335170256322109910 108721584627321366 151507812606348258 347836617665095446) (.seq (.w4 78183563069597418 56656496467968866 101119887535178818 327990750330430418) (.w4 88491395254783534 0 0 0))))))))
def a6 : List (Nat × Nat) := [(531,57676845997282750636043506589885318484938254497326677344994356399279180357678),(1335,21270183533373849303421891734608928809),(1754,105325098488779261598742306123296867017912670847155668371222118464),(286,316941969828943751307971526673),(2255,37782510936673763386056721),(1076,900814488642060332),(2381,42540468421846848096371844154865614986),(2052,348485535542379614619766008446153916776465),(628,4952190547638626430632008054529843720790205946380842805036783100222487248352216891598555113518730524035248275476398110727187156732878862)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 78603925287799249 63545344724895470 112811841061324554 60450073505501394) (.w4 106900737537025946 88499392485329902 71539175527521 38389592416527314)) (.seq (.w4 271272116542833217 200630517491371022 96900597594263086 112802997497956858) (.w4 90145730796915730 356701009016195786 197106114793246270 128427710811802250))) (.seq (.seq (.w4 90709934896514770 352064127931057918 59326466108794602 149115923866789258) (.w4 26674485175947407 16818608762585558 203438738887573975 62841210631948250)) (.seq (.w4 304768931614624442 151507812632307478 61435832943840186 192003819275881574) (.w4 171915388565782762 20345902423408658 16537155245507046 117727353539199754)))) (.seq (.seq (.seq (.w4 149116971799480786 128285555710296514 110411950636344990 200765349400220266) (.w4 62559727065696762 125329780763726194 192749922482594334 63968240122923722)) (.seq (.w4 335170256323806958 106893388829755926 105632300519462370 128427710811803186) (.w4 90709934896514770 352064127931057918 78042825483200234 282396008854653742))) (.seq (.seq (.w4 70300533718715738 62982759887866342 62419474886362874 63404177755801322) (.w4 155596179299312086 128426181638295094 127862621733324498 236514770567800554)) (.seq (.w4 192353583117309274 70512920305181 127438648261809498 108588286004762666) (.seq (.w4 117730304328010430 70722686311927130 96900288421496782 108722976182175810) (.w4 111818685527690326 356701009016195786 197106114793246270 128427710811802250)))))) (.seq (.seq (.seq (.seq (.w4 90709934896514770 352064127931057918 7918643341232514 107318204131377154) (.w4 158127795969395726 306176985084657818 84796469275594074 62419818480731902)) (.seq (.w4 128292964780410602 111123132756207262 151507812577774698 109145214369205826) (.w4 274087427978536682 109115103426315214 335872547961897754 14566358217330222))) (.seq (.seq (.w4 352064127931320070 128011631577730622 111117042487202002 100840443255170794) (.w4 274089851373819682 85640864116574694 106895725309528302 128713248609736162)) (.seq (.w4 307310238222460214 99859130047204842 90145327057671754 89582780824626306) (.seq (.w4 62841210641648146 89863117612582682 79448552060028654 62701297752934158) (.w4 155736775009699570 108722976218222134 128426860200399218 246047362696677074))))) (.seq (.seq (.seq (.w4 43559779539164274 246119650042513078 246083426217173769 79452670994481602) (.w4 347836617391933198 128146106799040410 62559727065699826 246125379705315798)) (.seq (.w4 154320049753758857 43699400622807650 110977168416771490 296889556578673166) (.w4 108862786160101554 168116047496026998 306038639890595926 105626532409316850))) (.seq (.seq (.w4 92677553843538714 62278243509668642 304768940204820990 112811712047949590) (.w4 155587168249653146 127864631822324042 127687134989847638 128713218750482810)) (.seq (.w4 43699400580603274 197670426046572442 304768940204820990 77054996944201494) (.seq (.w4 296895092624002626 162914257902439446 342739755273096762 14566357988615222) (.w4 287882280018971922 76640622759715342 128433702086314126 61155062341895890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128283442705803162 76670657352115870 70304648520863277 342484684467143238) (.w4 306741103497125046 62841210825023746 151514792137007574 3030827527769106)) (.seq (.w4 50042792241464534 82967478039979754 34702560629033334 89590245587226154) (.w4 63545400559994622 108730453899020042 347836617665087178 61435832921951818))) (.seq (.seq (.w4 342178854019075634 34982627005765146 355014062059487614 341221341483964254) (.w4 21325554365703226 128705762439930102 76638183275432854 307018923345515166)) (.seq (.w4 197675141984227862 62983077673766458 73959781425809146 63545915955545838) (.w4 62559727065696010 61435833152643542 127864631822324042 61153829668326370)))) (.seq (.seq (.seq (.w4 128293106323492422 303186074299344542 70379492679302 264904798585816586) (.w4 303263356541011086 194297360708476133 54404292908224754 197107665237642230)) (.seq (.w4 2744791224878302 90707293486782194 107040160704431870 128565561879366674) (.w4 110419174745909146 97182648144824854 128005498368369794 350508589621776594))) (.seq (.seq (.w4 194295913314948851 7671066305860122 209212888644262222 161498082785300006) (.w4 215832872423926 260999040137765038 255939779338642294 48767191390035934)) (.seq (.w4 5700110970848530 127722709104263170 93386288041757190 92959204955588466) (.seq (.w4 356703087746157654 90145731017379390 77059811552070762 293370702725712522) (.w4 128706350862502682 97885889041861526 165861902573184130 352064127930533614)))))) (.seq (.seq (.seq (.seq (.w4 61435832965860918 350509053451636274 41453561913968783 170364114975653998) (.w4 9499954640257930 639857828102446 154745414669893634 294353708916081814)) (.seq (.w4 61153881342417870 59322244027745470 151684456162205058 349532205997162797) (.w4 45993698861581454 46238194127668753 163051989051841774 305192587173368350))) (.seq (.seq (.w4 157982656164727822 96900112339247614 111115565018449986 206676293826186306) (.w4 62983077886495846 104360775504299770 90849035973630394 304768931614626410)) (.seq (.w4 111819836533313090 155736774797239426 128565561916984886 347836617665088278) (.seq (.w4 4576722591131370 4619767874781586 245377161819660157 62982862976911878) (.w4 128292964780410618 110413183266268830 260965244404568650 57919126537965874))))) (.seq (.seq (.seq (.w4 38915571408110118 108721202255823430 39060155981730378 259732291055714318) (.w4 254141746958113846 20337750498804261 254107185305419778 164736548035692134)) (.seq (.w4 261005538551301731 57492451694150898 306179227107920910 164735985441768638) (.w4 107034302400759950 356703087746157654 111818685748809278 206675898788809694))) (.seq (.seq (.w4 90708363092495462 128704572745910014 97885889041861526 165861902573184130) (.w4 352064127930533614 128426005544635958 76634931930400466 44552143695357674)) (.seq (.w4 206391533355599366 164734993258186094 330914047885380742 57069070855773818) (.seq (.w4 640947686442590 274375372193865470 111819376967750590 249711862971966594) (.w4 144150830 0 0 0))))))))
def a7 : List (Nat × Nat) := [(272,174245675893477632073118030261670765780996),(1059,310372747372658956470398430057098828365829),(117,85738613430448639955391188858728153092),(1366,211455170088587699116585054879181537270765894356595082025886711822),(709,5050862269499109917110446904934417),(544,4442357794948538384504881989124113),(386,282119325800249421312198753841338605087573026567061518),(2154,18882490653017536302080286266187643053564827297365284018708508),(1468,2765590526369051310398982297422305277451272209),(1818,2305063381481931251439077250883855233086318846423016734782),(1077,4543576702255337151723507791937553),(32,495228004210219854092694724625),(1805,11693429345707690301912549152984650259230261329934),(408,95792573345024911346464562537288689511075736692539406),(1400,4442342931201896837794540535775249),(1170,102027660855616251095338042142797784624228060214974095231331598365),(405,63308682265641701563786479578204340253),(1949,29345471002288572841167517886519026671281432569044919009551844649846873811366193968422929),(1099,1427417850672891423566670690666796322962800644)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164600101310243117 31878636846259830 217653921025166886 67349010748873046) (.w4 34270637242912298 94927575665675314 128707841349979130 97889994911981714)) (.seq (.w4 328835892572916426 76634931965790742 111115294455563978 92959638704948974) (.w4 304768948795018010 356709779367733014 128005498097700418 99899129095327954))) (.seq (.seq (.w4 127719277180298769 122794749451639990 342495121284336986 69878007697448446) (.w4 352064127931057918 276769631769274266 350511686497537598 237361357069526527)) (.seq (.w4 164312265381977270 222998917786697734 112664107091952858 210056707962375726) (.w4 128714760447010062 103098656559146494 356701099178527410 111820686936837698)))) (.seq (.seq (.seq (.w4 62701297877984358 62982008349198066 167410560360580858 92122674178232986) (.w4 162912943581759238 3036471130784882 155596037544545850 3071737128881718)) (.seq (.w4 29204843510432585 30470407162111506 86205600829345354 239751600784477234) (.w4 117737262209764338 14570077610511706 3029152399557010 128147472635335322))) (.seq (.seq (.w4 99863373680550998 64952423261604882 66781855986157506 63264312129816302) (.w4 128292964780410626 128005494077728414 350509981190656210 252979047975521047)) (.seq (.w4 46662519926230102 162767868222703182 338264363755674947 112802387883004126) (.seq (.w4 258752166851548075 177158276407038890 111825927024350113 212504504374186) (.w4 127720200594201922 62982295989717094 63404177771529978 155727905946280406)))))) (.seq (.seq (.seq (.seq (.w4 127300324681125430 43569138296884290 30515547541016126 327290099553081045) (.w4 68611567907575542 62841210613599002 92114595299920382 350511462894077702)) (.seq (.w4 128707618113095995 231868901235688290 122797128749222282 108016432495264158) (.w4 128284138397436402 76354711084279454 128426860195024418 90004993389168338))) (.seq (.seq (.w4 352064127930795766 86070604532262634 30434914901232534 305333870149961786) (.w4 128569650659657982 170791150604059802 99719762664033382 97182227405678086)) (.seq (.w4 306043660979080298 99996294104815638 101404308913587966 73397540140418798) (.w4 63264312130864910 40042145601881858 43569138296881534 90007656097975882)))) (.seq (.seq (.seq (.w4 110417860424697590 128004647729958434 352056701993685202 99758391811837502) (.w4 287423282069047609 70302045802005894 216392729636971022 64952659736464350)) (.seq (.w4 63545915956070142 76353353900427018 43569138296885782 90007656097975882) (.w4 110417860424697590 61435832965860918 350517329880098582 180779114436141035))) (.seq (.seq (.w4 308427148619744530 162904946612838362 308462719451464818 111825927024350113) (.w4 231868605073399294 30473555609062746 105627408731016750 64952659504335634)) (.seq (.w4 96336728540776514 155736916518831886 13441652127239138 197666234159138006) (.seq (.w4 304768940204820990 127863055568669762 61435832965860918 350517329880098582) (.w4 9085687812360979 2886800276662058 85079559188719270 60449794335246730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197666212577611338 162627139322053746 304768940204820990 356709779367733014) (.w4 151507812544482882 350509762146799154 54402849929724287 55107817281360086)) (.seq (.w4 4575306500211666 111679120576941614 218216927007149642 241723918570425430) (.w4 98315407134624458 128149753191670938 99857132857131390 62841210641648146))) (.seq (.seq (.w4 347836617660768726 155587168249653146 350510616867835446 352215495641879) (.w4 351464702080130338 262413489055137882 101968195442515630 42722918133081210)) (.seq (.w4 122797128680413902 176987667435949198 241722673013787734 90145773733612254) (.w4 128149753261401242 62841210641648146 90003524384393722 352064127930795766)))) (.seq (.seq (.seq (.w4 155596179295374910 114352007578978442 128002620532001558 242109792514281682) (.w4 58617535465724138 41025525519679498 3316133747556370 263390211647020758)) (.seq (.w4 50037140050215906 17981058977432790 111113924249195409 182612090351714814) (.w4 42722638863205650 263398028556959746 211035964753123366 62982008227696034))) (.seq (.seq (.w4 76923781530715898 99856737734430258 151507812544482882 112945203958583822) (.w4 128283550260463286 200765911983400606 56652204819850986 263397989790325782)) (.seq (.w4 112946801686285446 260295713601262663 120261461752086530 127722554247290778) (.seq (.w4 182610243394930622 167556224235409974 327857967245626474 111116909282919962) (.w4 62841210613598870 304768957385214522 128005493850580758 112945203958583506)))))) (.seq (.seq (.seq (.seq (.w4 128283550260463286 350510006887982750 69773038987805647 356845328416187789) (.w4 214450051460308374 117730802429404925 127441719233677526 109705845304265198)) (.seq (.w4 85218694647322574 57352354332741166 71003108968431634 127298585347165178) (.w4 304768948795017714 76917661037700886 61435832917757106 112945203958451762))) (.seq (.seq (.w4 128283550260463286 288768838536079006 192890883323795849 80715417221014346) (.w4 62841210609010510 304768931614623514 80899568133671050 24840967941068245)) (.seq (.w4 27522582333653699 117728513218117802 89441897289944646 122794521669732842) (.seq (.w4 69738687567695402 30895776456058270 75649133937364014 63545915956070142) (.w4 155736775009699594 114351556629433910 127861883043646230 356701009112009794))))) (.seq (.seq (.seq (.w4 350515526198300222 27514430236033903 117726928375185578 231168087105407974) (.w4 55102620384434722 211883018289613182 331510407373064442 168821182199696966)) (.seq (.w4 71712388248701262 62841210609797618 62278243508619450 304768965975410846) (.w4 76923923085862678 99856737734430258 151507812544482882 347836617373453378))) (.seq (.seq (.w4 35221956600337994 177965906540036350 263398033005022294 41870822327525382) (.w4 164034552790582406 57358328312954898 120261487350974026 112946801686284474)) (.seq (.w4 128283550260463286 288726275410175646 284641838919747771 151931124699700342) (.seq (.w4 255650891029480746 356846445107684750 162623471346851222 43560097486148114) (.w4 214449029487428491 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1872,705099128526865960502776227913384776499260),(1258,1256749619063123177428971070929181313785737790904676605996),(100,631423777865708737656935276682),(499,35352758373164373141345287324815334520156647718942),(2191,304927065027839851588846700533598721908753),(709,7379472288206442299409),(1864,172881056735826856718806155665028008894493),(1426,7379472291505514217516),(1297,174245675893556869908145755257505946656830),(243,272254475184239386365479572566036294500384),(495,958227857466161414852478165173),(2051,495228610333557304424225144864),(176,1317203867398980748761710886934),(558,495230725953741630025280880672),(226,167635426810859198988747547800251379833532389754380304),(1523,409844610332934148)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164034179295027097 248480511967962510 40744780674703366 56648589262258194) (.w4 43560097486148110 128571961386763431 98026884229438974 334748975912782538)) (.seq (.w4 62420467001664614 110410906959415018 64108114272257718 120266821731552674) (.w4 200764425996796810 127870623301969818 128002620532001326 62841210609799378))) (.seq (.seq (.w4 99856737976918486 127694303290269710 327858671652639858 175859212007835014) (.w4 162767868222703518 53129838561266826 334752918589212326 64391148320523958)) (.seq (.w4 127438768627849254 128425756414511290 62841210609796818 288726004746756566) (.w4 356703787888088650 350517458933583422 213853897362801831 307025640636753178)))) (.seq (.seq (.seq (.w4 102108099439960918 110413312140971142 122796720684469386 31880711364609830) (.w4 356705291080633894 91694375965232702 151507812544482882 304768948795017038)) (.seq (.w4 288726004746757910 232999481704949482 159247433840266214 12180319250882370) (.w4 111260567347855370 62419092635977630 76917789912401642 64389357346951694))) (.seq (.seq (.w4 127438768627849254 128293106417469626 128425756414518942 65799399457621714) (.w4 352064127931057918 350515525967350962 327850223466355607 326447414108165482)) (.seq (.w4 248473313495420462 120262372145174498 288725356218876810 99996079334296050) (.seq (.w4 62419028206749438 128292964780410602 127862355702654622 128426005510031918) (.w4 200766650790381266 241438907827726058 62278243605743398 127862355698328022)))))) (.seq (.seq (.seq (.seq (.w4 128426005510031918 350511338400450258 352758521245899471 55109191622395546) (.w4 127303412931956270 62559727184452302 92114668319868750 91694375700072198)) (.seq (.w4 61435832917757106 188385939621217974 128283550031088778 62841210637325898) (.w4 327851391799206358 350511338400458518 197811425492900559 316739774513743674))) (.seq (.seq (.w4 13018645136477458 167555348015423014 331798634228812490 62841210636274190) (.w4 62278243477423958 304768957385214522 112811712047949590 127862355515352986)) (.seq (.w4 128426005510031918 110413183266260690 350515525974955594 46662300970158711) (.w4 256393486692451466 85218604627593509 214276573482132098 74038833512818)))) (.seq (.seq (.seq (.w4 127727004010485958 68612963745859094 112803366884149350 356701009076621838) (.w4 111121058505887294 201046918864904726 155591420235424598 99997032862257482)) (.seq (.w4 352064127931057918 61435832965860918 127545023111958066 310825101850383658) (.w4 63545400570742886 62701297877976842 157143647138809586 192887155307908678))) (.seq (.seq (.w4 110417929418378250 65233726433855258 76915835618661562 212921125112830) (.w4 318283965380631670 99856737794068806 304768948795018010 128427581775750934)) (.seq (.w4 94227139449652946 200772642270021302 208407732549265306 330524600669903229) (.seq (.w4 120266589862172870 122799898905614882 212920907274018 108442158410046582) (.w4 111961450198796094 201049199722171322 111121960411010914 43567063871982198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64952444733818550 63967106219051802 79448680909047534 347836617391933198) (.w4 76917789912410010 99856737734430258 151507812544482882 90007750676911602)) (.seq (.w4 352064127930795766 241726790683043562 110410404423076758 114351556573730378) (.w4 62983077732354838 128433702268765946 350511338400450258 109708001133366835))) (.seq (.seq (.w4 352346513679648630 33432212545801774 127303412908107554 63122694173165294) (.w4 356701434187286834 166002665785986102 99999687164896830 96344803079161598)) (.seq (.w4 128572996423321358 328843146957622150 151507812632307478 122793873111584322) (.w4 350510617050680894 188523807899034155 41448056008810762 307582491727307694)))) (.seq (.seq (.seq (.w4 107032760475388938 63545916202486882 103797821398517514 8094280453268086) (.w4 54255914556261026 41165730412299482 40743505312943122 122793873313045530)) (.seq (.w4 128293106349573846 327851370043090590 352064862431285774 128709056752456010) (.w4 154323892655597290 41455456160783322 8129245705076966 263252820034262757))) (.seq (.seq (.w4 62982119935910994 253119815507183354 263295353262115926 263253142057984069) (.w4 28218113485511250 170225254228495850 127728953767175330 38641831600793358)) (.seq (.w4 41166958737424386 641043240126046 43699404867313366 62983172173008290) (.seq (.w4 63122694200952570 107041187287993478 344457942959723174 310399698225795426) (.w4 319403736307535434 61582686465888782 347836617665089074 128425756610727022)))))) (.seq (.seq (.seq (.seq (.w4 304768965975410386 352064832350654794 319449610951659062 201193725367488045) (.w4 103092480203622502 338407192786700030 167980197535616578 63404177771537498)) (.seq (.w4 352064862431289814 350511338400452938 32724784179091031 61574526236951386) (.w4 347836617345542042 83389480010878514 266490323365727578 33143680980422186))) (.seq (.seq (.w4 356848889170697618 304768948795017522 162626791384098582 37936477729391318) (.w4 13589970162352810 128293106349573846 25589735229564574 33143861364858517)) (.seq (.w4 77345233621552402 322079453722512730 106890902044607362 317295319946695398) (.w4 82826320505932818 92114603890117490 155588735851890438 96344803177080210)))) (.seq (.seq (.seq (.w4 344464303560394510 37936477729391834 13589970162352810 356703066271714390) (.w4 128145230830439998 327857451770777158 128005498368369794 112662234301272274)) (.seq (.w4 230184134762014442 3307333295482254 25547739221001142 252839607406760254) (.w4 156574379545398402 91699946529164166 111539585622281794 63404177771537498))) (.seq (.seq (.w4 47218065297318358 253118067222578662 288441501733946422 61582656385253762) (.w4 347836617665089074 128145411082489250 128005498368369794 55566820244000978)) (.seq (.w4 117729758782628945 298997650959043930 127300883114695494 55524261384620166) (.seq (.w4 23996899494006318 122793873322999826 128144874345010774 62982120141825126) (.w4 306284282 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1821,156560616578603227170947151),(908,900814488306450476),(57,389142535259763842709744359643768918458375718794682393),(2336,717042293099728399077442225585248614298603778798646373039507068358863061497774096)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128433702291186133 151507812632299218 128293106349573846 350509981191448222) (.w4 239895950507025539 37788498807291918 76779801174934570 61574526028286998)) (.seq (.w4 13586139202529178 127870623301963170 254384820538350411 41447373188169938) (.w4 108444950058437906 64113427290464202 128572674267090266 103793998712611382))) (.seq (.seq (.w4 208221528588355998 122803317903134242 62426952674518302 103092192408962794) (.w4 61574891039426302 347836617665089074 63545916042585490 128425756395112202)) (.seq (.w4 111820558149813970 110413630109585934 62559727065698734 3353212292374998) (.w4 108016436984221089 318141015998665782 76497067907029046 3311228987442010)))) (.seq (.seq (.seq (.w4 197670872776118934 99995886057622594 77618642589517762 62559727065696466) (.w4 128293106349573846 96339563475707550 352064127931582222 97182648209181230)) (.seq (.w4 61435832965860918 148979965464913642 31603698656421366 122796772188422550) (.w4 96760908141759834 336717831861508314 329680317676594618 111818900176309818))) (.seq (.seq (.w4 96901027140674690 155587211138370066 128293106349573846 128426886187001502) (.w4 151507812632299218 304768965975411378 29318618541270806 148970908665846854)) (.seq (.w4 109987096648950262 294318023099089754 148834440391890322 107600177147449479) (.seq (.w4 6403923026321030 258890279879379550 92966472081414866 352064127931057918) (.w4 356701043425873462 32724857243242046 241621779869142434 214274172637480445)))))) (.seq (.seq (.seq (.seq (.w4 241580436693654754 187822937968414854 71513398380034 128567103770919610) (.w4 30189189936784478 127727519339449102 309984344773298246 100560081586556322)) (.seq (.w4 14858690673446022 128286122919922866 94791760180618910 90856419031452758) (.w4 97181986726022158 111820682891692874 62982983243341334 128426886186993402))) (.seq (.seq (.w4 151507812632299218 304768965975411378 226772739178178326 50459331087373158) (.w4 128563702306898502 249889312794289130 120263527512736642 64817101781672418)) (.seq (.w4 96760285373080170 111818900276710218 329680317487195578 92961021878798870) (.w4 62983172171827906 356701043429672698 61435832944633234 96339434430730570)))) (.seq (.seq (.seq (.w4 352064127931582222 127870043468399014 339856546946027070 323628528418491949) (.w4 128002620532008726 110412487481430226 11156550466217402 109848712889566426)) (.seq (.w4 127870043468399014 310019872997183038 112670570884304429 61577274806970134) (.w4 347836617665089074 287316847556203623 309977485780258374 47082297235544502))) (.seq (.seq (.w4 154886324005832198 211108380606538 266072088254029198 258753764583088134) (.w4 61574568917011314 128426886187001754 151507812632299218 14849739963435698)) (.seq (.w4 162908610052427314 114359824419849330 166149974578766978 90011994104598958) (.seq (.w4 352064127930795766 2613102365746922 175860852882084122 338264286422832230) (.w4 45810054607339858 43137331032687890 159253837784617206 112803014678350706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128714760682014422 128005498097700418 63404177771532498 127860461617750486) (.w4 339811887654965782 328836631527099966 9081464847443690 127305298193097230)) (.seq (.w4 291961253183160638 128426310440914338 110413531159267026 257067027710811530) (.w4 40044439088604950 114349662724231694 356703066271720578 90391756407770686))) (.seq (.seq (.w4 127302253072550658 157701185664784314 75653742333207762 62983172186900278) (.w4 63122694200952570 128426886186996038 110414592202575026 327427675830028798)) (.seq (.w4 304768965975411378 257067027928125770 61436537318614806 350509817981904314) (.w4 288304067323402935 352477960957659230 112670570832142830 168114320811825846)))) (.seq (.seq (.seq (.w4 339818510696653926 338413326047969702 62982295999680074 63404177771529978) (.w4 61435833152643542 61577274806964554 347836617665089074 327147883468269290)) (.seq (.w4 2606991573588826 306746154369753782 108862768943009258 304768948795017118) (.w4 61435832929822486 356701043425873462 162907544762911714 350517329880089714))) (.seq (.seq (.w4 246370931364373175 120266886205740894 288309225338250178 354030346820329514) (.w4 128142705386529462 68614385483195674 62841210643613798 62419333158995738)) (.seq (.w4 63404177771529962 61435356411273686 151507812632301894 128707880144406230) (.seq (.w4 128286122627501026 112663750406383262 158023711815045514 264517447462231761) (.w4 127723018069541798 318281242362062710 96338249047680090 352064127931582222)))))) (.seq (.seq (.seq (.seq (.w4 128005498185387142 112952720057110738 128286122627501642 158023711770486430) (.w4 127722592870147065 355442553646288290 111818900264391370 89870878852719098)) (.seq (.w4 63545915955545838 62559727065696010 128426400868409814 128005498185385682) (.w4 127861887321444562 112952449536305050 157179286883208778 32872092794554461))) (.seq (.seq (.w4 74382071259668974 352064127931057918 151514792133070398 159247786056158770) (.w4 75410806158725802 109424220014186025 292242517820515266 304770353261518906)) (.seq (.w4 61435832929822486 634476293722322 14852866759794694 356703066271714390) (.w4 157135706027658814 69040363678574314 120265404418821102 181067534281280602)))) (.seq (.seq (.seq (.w4 71637949554390 112528463415944234 170225228486347742 68618998297601870) (.w4 99996822401517670 62419092631258878 112811841061324522 128005498185387586)) (.seq (.w4 356701043387207890 108720162973224074 162908502673919062 347836617373451378) (.w4 165863040915279434 157135705822791378 241857881688745706 277752685465899306))) (.seq (.seq (.w4 71637949554718 306744779723842602 292250253056607154 17101904891545714) (.w4 43567055182037454 165863040746194034 61435832928244082 128715318752907474)) (.seq (.w4 347836617451962790 241857881633688594 243271433855508842 62841210618973738) (.seq (.w4 61435833152643542 219103781714464306 14851071615893617 81138106305519719) (.w4 210482742987793410 112662496443176010 175215842 0))))))))
def a10 : List (Nat × Nat) := [(1057,511825888513408824237751315954217435856907),(914,900814491930394668),(1116,569518614139384681382354976785),(115,542278190508528264371803357201),(1556,141528257908925982358035829323290817072612591836518539256572248100),(2073,144821677590039766844733223299660261468767514845632187983078735878),(1336,8410067793459045550356631549679279928411438399082968722732513330618776185986883104074495884240453292895337381027082654627720234103827983496092013945399160126401585323626971140)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107877327256488637 218782960586789202 291822504593924458 127721532186756018) (.w4 1337493633959074 183873607997785758 351850307719466 250445755951161870)) (.seq (.w4 253405860285324470 277750958965984602 162904864730061190 110839016588513810) (.w4 97182227273421462 329687554567113834 62559726997021798 62982983201130398))) (.seq (.seq (.w4 62419333150476026 63122694200952554 128426400868409814 151507812632168146) (.w4 112952720057109558 127860461389549130 16301061217127998 175992231340220693)) (.seq (.w4 276768090084024846 162904864730056078 107034306756940306 1061065346817723) (.w4 82542672283896790 322077778612782122 2753316702456878 195418630672555898)))) (.seq (.seq (.seq (.w4 111397031419907034 217095064164701562 302376544665278806 97182223062862674) (.w4 90856109778209898 120268629972164118 33575780417211950 14848301208765030)) (.seq (.w4 96900597635681250 62841210620414478 304768931614624250 61435832929822486) (.w4 109990970801197382 128293106349573846 350510642601731742 120263506239062479))) (.seq (.seq (.w4 97182223048317002 128149753414093314 62982789908465390 112811841061324538) (.w4 127861887321444678 112952449536305050 61435832910155338 203200445570158134)) (.seq (.w4 277746556628444209 65940728683793462 14707482107121058 304768948795017118) (.seq (.w4 128011360790325014 350509259636150482 241858664631405395 182470042840536258) (.w4 71513391695046 125328260360248638 76493167944345378 162625614563053122)))))) (.seq (.seq (.seq (.seq (.w4 128710632926810642 61577274970017114 347836617665089074 297309986521912387) (.w4 182610239119231270 159950683362759874 352480937387299274 160091652624288482)) (.seq (.w4 64107843707406862 71513635229018 182472830283750718 109989145425026558) (.w4 151507812577774726 62278243472444994 61576098194596310 43563215812890162))) (.seq (.seq (.w4 162766833354477118 350507210924168846 122795501115711747 352480937545630082) (.w4 188382696792460002 97188605352680958 62278243563539562 62841210613598870)) (.seq (.w4 304768940204820990 112945191027156758 128002620532001326 114355409114565698) (.w4 303081851342619086 356703066271715538 188423009475694142 344177352741298401)))) (.seq (.seq (.seq (.w4 122804232720423010 108016471149448466 62841210612418382 91694401516151254) (.w4 64112125788360258 120270927965653598 356703066271719846 151507812811214398)) (.seq (.w4 27095558503638762 356138265248867410 30198020386786862 37934459010092078) (.w4 93390097717854226 64111675064912982 62982120117833050 112811841061324538))) (.seq (.seq (.w4 61576007813500470 347836617665089074 16258669755173954 5981679511774954) (.w4 348256708237272802 117730656672484482 63271149964429258 62841210612418306)) (.seq (.w4 162767868222841302 64109853734014018 59885422707935838 327851370269048850) (.seq (.w4 203159188092430102 128293106349573846 125293171758671518 237505148188035122) (.w4 53131749858812022 633325175374166 111965474626935926 168116631513009094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 335739283887039894 62983077712438362 62419333158995706 63404177771529962) (.w4 155729473609343446 356703066271714358 128707880136150590 128002620532001326)) (.seq (.w4 350512914637066450 12039457017468095 82401805974701934 177823493823863990) (.w4 73763968586822 263394094339136534 159953045485198414 218784901870717666))) (.seq (.seq (.w4 186832428233727486 82825912478272554 304768948795017742 61576007777462038) (.w4 91693920706956850 162767868174863938 347836617522087126 64111674860965450)) (.seq (.w4 16258669707071030 211828962862826 55108465774893202 61576093899752282) (.w4 75379068806939 31606082611385066 127722614426502334 128002620740282138)))) (.seq (.seq (.seq (.w4 356703066271715538 43563219927108746 128282716811105934 188380450440685214) (.w4 64112641407355947 117730656480208178 108016471149445526 203160313356028970)) (.seq (.w4 304768948795017038 127870623301969686 128423454299458094 350511338400450258) (.w4 327428758306723051 127721605057155814 33707631454522786 16258669741409210))) (.seq (.seq (.w4 96336728540776550 352064127931582222 128005498097700418 350510642615619794) (.w4 219904282024772047 127730018938716566 62841210609797538 347836617660768726)) (.seq (.w4 107034787760908186 128002620532001326 16258532316221650 300835419219928810) (.seq (.w4 220046952436403690 117730579118492498 62982033949917590 128292964780410618) (.w4 128715318800623262 128002620532001326 127870765035360466 350507210919974542)))))) (.seq (.seq (.seq (.seq (.w4 77760406698754467 82263151624915110 171069765322869742 52575401445101126) (.w4 59886560866143322 638200077160902 288449378885379286 34272990856552982)) (.seq (.w4 64108067161048894 82826105754946550 63967106219051534 92114586709723970) (.w4 109989789624764166 61435832910154722 110414592037424694 304768940204820990))) (.seq (.seq (.w4 86487080045324054 277746702760349230 263390211647013282 112947583337432462) (.w4 162633053508273878 128715048232092886 16258532316221970 31603697841317610)) (.seq (.w4 70817826934106 188381013008129342 356703066271715538 162767868217330826) (.w4 16258532316218582 188416240607235646 31604493280552533 68189822472259286)))) (.seq (.seq (.seq (.w4 90425835647731598 160234516211763650 97185912327311810 31599236245034174) (.w4 122793873382379054 91696673551619306 65796676387277794 90566555966179634)) (.seq (.w4 352064127931057918 128002620532001926 127861887321444562 112952449536305050) (.w4 350507210919972426 5985906868914635 11048234286255658 22877961743174038))) (.seq (.seq (.w4 291829844621069870 4715975065282078 289990752249905186 348686488400101394) (.w4 40050439041392746 128427921110666306 356701043425871570 14848301192514698)) (.seq (.w4 122794796591418546 43878840066313790 90849014499448905 62278243534577174) (.seq (.w4 128426400868409814 109990970801194706 128293106349573846 350510642601731742) (.w4 127297717752597015 20154070 0 0))))))))
def a11 : List (Nat × Nat) := [(1966,236857797601081263217424667063472781262865),(1443,60452637313757646575616044),(1296,7139903410002415992309621717336108),(115,900824390622052396),(104,60452711222367964992208929),(626,7379490357585969217580),(311,60452637372340726084993068),(645,7379490357581472923692),(153,18270710865603931113339507121749064073629466361873)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109849537429055385 88175526129369550 90856663864512050 49752516989715047) (.w4 263536352161894690 127720192004269982 43559590548408738 88175526129371670)) (.seq (.w4 151507812544489238 128293106349573846 16258532246890142 86773107742771659) (.w4 14857694224518702 127861887360109538 128715048232101786 88175358626958386))) (.seq (.seq (.w4 50033592634082527 127297507158197538 114351543674934338 162627134964827358) (.w4 127861887276224066 128715048232101786 88175358626958386 178103315191861775)) (.seq (.w4 194155755457020262 283515672713430290 195423913220972674 111397035714875606) (.w4 127726235253544518 93379776944606754 97886412915544434 165869191071599722)))) (.seq (.seq (.seq (.w4 162626078614689422 88175358894083418 128707879827344434 128005493864597206) (.w4 356701039109411026 96900597882490430 62419818480731902 350517458893473514)) (.seq (.w4 128996059352835863 352059772916015750 170929804173878942 37227077964333910) (.w4 126600077392154286 109987491774138270 336999998397812110 311104210194992446))) (.seq (.seq (.w4 107030913750993886 62841210613600582 22452631043116030 63264312359850534) (.w4 235106894466451202 328973881182460658 350511660693398766 30049144039047935)) (.seq (.w4 162062609025535746 62841210613598090 304768957385214522 162210716679868742) (.seq (.w4 161219399403901446 108025512261919318 163467277924635442 1764778579135454) (.w4 107040899380347014 199743693940660978 138706787144503970 256080705651807010)))))) (.seq (.seq (.seq (.seq (.w4 108448012375099218 133777959985152766 14428854695175530 130824933786586110) (.w4 233132334509527858 162062484453530138 310964469266190898 62982158583405298)) (.seq (.w4 63404177771529978 304768957385214522 332637806254035430 72020207272070) (.w4 294036621432792198 219765816712299298 206956819628625422 289853090048845022))) (.seq (.seq (.w4 21182514805281674 310822133994824258 327435771913900706 150803631140573986) (.w4 242706796015587522 62982296022354022 63404177771529978 155730779101667798)) (.seq (.w4 54115164196110814 26954787706830850 350516204630123758 221169880051786975) (.w4 48631453097335358 242706405161504614 304768948795017118 328973881223479842)))) (.seq (.seq (.seq (.w4 97179882202402034 332642543608991582 161222607707513958 304633505914267370) (.w4 180496475253572478 19211146275398278 56648438986507306 107876107616976898)) (.seq (.w4 108026043590485738 310966694092803062 62841210613598090 304768957385214522) (.w4 71513497866726 104684203680801926 135182083655405413 162060134845842302))) (.seq (.seq (.w4 62841210612425350 350516866054300118 17381365639583887 98030324407141926) (.w4 104641644770430814 48628794458839182 332077918570882150 62841210618977010)) (.seq (.w4 162345643096089046 116605929128005822 162069369320309502 135153308568724102) (.seq (.w4 133772771758769702 138556068236166814 248900903249184050 97182227392568342) (.w4 75651354376342634 304768948795018010 328973881228464614 162063442063330442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218118619504517766 13164876024978025 111115887170493550 327435772071450150) (.w4 126597594961352758 22025994621750918 150945558419931738 62983077671274222)) (.seq (.w4 63404177771529978 37511293178159574 328973881230820818 332633876322651190) (.w4 18975073461539326 138702479383140629 242711288539320830 56648151193429230))) (.seq (.seq (.w4 350514529748320258 49900886585410919 20760263629414978 172334310897942542) (.w4 306041483358175730 310964426316647510 62841210641652466 155730779101667798)) (.seq (.w4 328973881226241262 178529366273402602 13169523013651774 309559452308016126) (.w4 208226622610538986 64952358913909314 161224093721233150 51721540364210502)))) (.seq (.seq (.seq (.w4 332636612414603266 209636303606845950 352473159639686 162345299405899058) (.w4 76497479082157802 99997410798281542 62420024639162110 63404177771529962)) (.seq (.w4 350510032761332182 83671303885592631 138700920422081850 279865787870022766) (.w4 218076962581584414 327853045141804494 209629066623657098 112942656999990494))) (.seq (.seq (.w4 310964430621845150 62983275277130482 155590213545690874 328973881226241262) (.w4 138662434288503862 339530107648941410 334326127844331266 111118460033246310)) (.seq (.w4 103097617129872754 63545915956070142 155590213545690890 138847571748652478) (.seq (.w4 108729861199303166 108026572137539306 2045256994327950 132230307156790238) (.w4 318006016775102994 138566659493527898 41028145519853578 111961450167084538)))))) (.seq (.seq (.seq (.seq (.w4 138704545282594838 111114581553780550 138420386000868902 17527076792640614) (.w4 151085011923045482 242706796015587850 74382814240507806 96336728540777330)) (.seq (.w4 63264312130864910 352622529600489218 150945558469743106 62559727065699826) (.w4 19211146199507414 72020207273002 162063454928839814 199541271041614470))) (.seq (.seq (.w4 37225634992165929 138697754744265266 172337278676837758 150945558458864126) (.w4 62559727207916166 62841210644531994 304768965975411378 19211146359149030)) (.seq (.w4 71968667665450 256680691106522246 280006671574961921 339537340486851118) (.w4 62983172328590454 63404177771529978 150805169050952150 310964426305245670)))) (.seq (.seq (.seq (.w4 111122290993472750 352473078504558 162345299405899058 251006445743089386) (.w4 150945558343915750 109987998613439530 286057142077529055 103235176337711370)) (.seq (.w4 112101642479016374 339533414947165506 46945996147983842 256642624944540758) (.w4 199504806479200746 162204561822394014 163753060753150470 62841210644536050))) (.seq (.seq (.w4 90007656229835078 161224093720970998 72020207928766 162060040456709254) (.w4 199541271041614470 334332170924789605 22447683201606230 116610503346559458)) (.seq (.w4 347833525085738534 103097617180987902 63545915956070142 63122694200952586) (.seq (.w4 62701298003678706 4719626028779250 350516754235064866 130815927199367935) (.w4 112951367374803894 332642543608992230 199530576311419014 0))))))))
def a12 : List (Nat × Nat) := [(2471,13423181868),(468,4543767345020833589861295451381777),(1571,554659100914823290422154469421),(2412,40878649485759742841526779563037024301),(1783,85740236082658002173178790039037280301),(191,554659102427577931893383372862),(1417,85574224852237097232480535864909832237)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239998691393610885 4161194197715934 163471594415788850 69878471739384454) (.w4 62701297752409854 332637973896693490 107040899380347014 224972999601923818)) (.seq (.w4 106894694538225054 75653806951698942 63545915956070142 332637806392968970) (.w4 150805173168580390 334367784726368450 9367119872070853 150666346818247166))) (.seq (.seq (.w4 162210716596118150 161219399403901446 328973881230820550 184865491171256042) (.w4 348545012286953778 316877088686279610 122090190018644234 62841210631948238)) (.seq (.w4 73115163222148950 62278243501541430 304768940204820990 126596637243150822) (.w4 138417650040767094 162069833078865970 309273252838974702 316916336309772890)))) (.seq (.seq (.seq (.w4 350514121436240121 316873747325950203 138425522496284062 163892071514051510) (.w4 64952659646943782 63545915956070142 51721170997020426 224973000758460418)) (.seq (.w4 309417456394640138 62701297877975806 150945876429965042 347837304678715910) (.w4 350516204788978174 197808784226025595 211890294059502306 62278243623044894))) (.seq (.seq (.w4 64952444733819378 304768948795018010 223185168860907638 204002406118659385) (.w4 326585205347522130 122090159872609598 75651345746434246 62278243505212186)) (.seq (.w4 19212602102450866 76211946558521346 62982158780143430 332637973896693498) (.seq (.w4 23122269223330438 17523288546284858 242702054249143754 204044870381142562) (.w4 203970615810136261 223143013673408082 77775519819038 162345299397125254)))))) (.seq (.seq (.seq (.seq (.w4 209630814770500098 62982158598873742 309416288318064378 310969631827234438) (.w4 6127377823278826 12177054881488818 126593381703689282 112098090270925926)) (.seq (.w4 252979026236342534 189510864427884306 76215747609562974 130815626531381902) (.w4 69878471739379910 71947203184382 243553089230021766 26960671691444074))) (.seq (.seq (.w4 62559727065699826 162345299320447446 162069832993280514 225014756413744366) (.w4 108720352128344149 309555397956010474 314865589320749254 119275410303157594)) (.seq (.w4 32018420816356418 217513514145087546 107878083067189022 262133027540897630) (.w4 224972193014293130 162069833038630762 64952358999232706 332639086067910398)))) (.seq (.seq (.seq (.w4 304768940204820990 328973881182458342 350516204504293978 293234436160395515) (.w4 47076700592866974 256079580307195186 122093192193835066 97467348742382998)) (.seq (.w4 208225338207438986 107884731833584778 311109673488556718 162063828589806058) (.w4 162345642908258494 65796710748068594 62841210641647414 332637806259282390))) (.seq (.seq (.w4 309421407635308678 338516337837286022 91693448026330658 63404177739810542) (.w4 155727948626725658 55387345456564342 327856575699291906 203578282530507862)) (.seq (.w4 295481915366772574 163471594365062134 67908365945741958 332642354538022654) (.seq (.w4 150805173168580390 71947294806210 204676511124759686 282258681741642718) (.w4 111113589242396682 76216146796939038 260016068355360050 203583964638152058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 242706787413856818 62982098431182750 4719626028779258 84100688778429886) (.w4 245520540883160462 310968923157636334 108025871953929962 327425820552661730)) (.seq (.w4 105207313619160306 222721299493751506 295482082764458606 99995886057626354) (.w4 63545915956070142 155730951034046218 309421407635308678 332637999611317894))) (.seq (.seq (.w4 295524238079760198 138844719903477597 163895202818761390 90007656310837798) (.w4 161224093720970998 309421407635308678 310964426404597382 329088450830869742)) (.seq (.w4 108019284443862446 49333766039739502 163471594403725958 304768948795017154) (.w4 51721170996892134 242701852662235138 55387345359709930 111826171791347458)))) (.seq (.seq (.seq (.w4 122096392145281530 138417650025171886 85923795150637678 130824513033807194) (.w4 309418233783589698 310964426499883774 99997110148602610 62841210644531138)) (.seq (.w4 92114621070510770 352622529514374918 150945558469743106 62701298003678706) (.w4 350511634917820146 126604179185369855 240031911726744518 306039309869851966))) (.seq (.seq (.w4 138844153063220314 14146447697450490 102393929739211262 96336728540777242) (.w4 155727965807118546 62701298003678706 350511634917820146 173039609070524667)) (.seq (.w4 107038047543173718 242711288551248434 71947334254726 281656180633576582) (.seq (.w4 69741930298680634 111116329548850278 209636303630697426 116610542072169850) (.w4 224973099425927990 82833501778283654 62841210613598090 51731178275938774)))))) (.seq (.seq (.seq (.seq (.w4 108723062282846210 354169970937407210 209633602181727198 235252210412618362) (.w4 256777027229125718 62982158619186686 63404177755801338 328973881226236230)) (.seq (.w4 213151158990212970 62559727065699826 310964426326090198 191159664928695534) (.w4 267897672423769434 2044333753181250 132226596223523334 133775108062779590))) (.seq (.seq (.w4 311247352884036562 69883569929130494 161224093721233150 70955016856814) (.w4 350509044871013510 34420656162510419 310964426371176378 62841210609010790)) (.seq (.w4 304768965975411378 350516866049184230 341645112910193979 135179394924488150) (.seq (.w4 73115077552837118 96336711360383030 155727965807118546 62701298003678706) (.w4 109850529830209266 106896119571392234 107885685403231022 240028462965269818))))) (.seq (.seq (.seq (.w4 76356222902140978 199499626819554422 162069833051344742 62841210618977010) (.w4 155727965807119026 62701298003678706 4719626028779250 309412190941806594)) (.seq (.w4 312338177160716934 308567048693023714 347842145154310758 26955981546267270) (.w4 138418740928485291 334613499956628326 33429390595531350 310964426207200158))) (.seq (.seq (.w4 92114603890117490 161224093721495302 71947454452038 334649259655242886) (.w4 76501444386300741 62983077683726118 62278243505211130 63545400573758130)) (.seq (.w4 62701297877976842 242387509394605810 18789556609291094 22447683284179434) (.seq (.w4 138565761836715250 32444215290825606 135179317666841070 150951223699246950) (.w4 103097617043886634 313362174 0 0))))))))
def a13 : List (Nat × Nat) := [(1705,37222542271180745912734106707640328204),(1585,40047172057012696593007339765148819594),(1406,116972908185696892777521297),(667,34065321443521621605736162115266650129),(191,67707409964303946764329022),(1598,42041723982071546960827602893007216685),(1229,4543767364062780488001541527412753),(1514,67707409964303946764329024),(2377,4990027421598081725185304627109933),(2390,20556655878059120504198773027063677057430108767904232865041828111322144103539683867797996848387814567829618147373)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63545916210874105 63122694200952586 19211180423708806 328973881228461502) (.w4 347839207509790342 197675434148827646 62559727065703662 26954581392171478)) (.seq (.w4 109434264850638570 297597122201325230 103795510551449442 40888464467757946) (.w4 111120061986050850 347415598972471954 32722477633310426 138847164040025926))) (.seq (.seq (.w4 163753060752101890 62841210644531862 51722961912531634 109855649147454978) (.w4 26957734059642502 62559727065699826 162069833002983894 336478847211348614)) (.seq (.w4 111115805601503509 296473511767253634 310964078434520170 62982296022354022) (.w4 63404177771529978 332637806259282390 72097508556934 116567073818485894)))) (.seq (.seq (.seq (.w4 126603066684807874 327853045128960666 256080207434949770 99996294247420098) (.w4 62420024639162110 63404177771529962 75116980675030 332637136216073350)) (.seq (.w4 317760761101230726 116611323630914957 310820798269164242 40894232913973094) (.w4 99996294317280362 96336728540776514 161224093721757454 70512770617670))) (.seq (.seq (.w4 309274622935245958 133771985682498494 162068707881190322 198373524180805354) (.w4 322220741007710310 111123119826216038 256075281133145330 203577466424595254)) (.seq (.w4 133780678699324194 32863219578769154 334607371050222526 347833525058738090) (.seq (.w4 82826320731640318 332639086067910398 304768940204820990 71947160326630) (.w4 116566648616723590 111114259554047522 62278243704836606 304768948795018010)))))) (.seq (.seq (.seq (.seq (.w4 65981394592403942 100138586492571309 216954386890820630 111825927052399266) (.w4 138559031612087406 60870044026867558 310964426232759994 92677553843538714)) (.seq (.w4 96336711360383810 197670554835420942 62559727065703662 70882142921174) (.w4 35441359414830214 122097564574360149 135181795904656086 138703660591817930))) (.seq (.seq (.w4 195136756055999962 59603586912030222 1759229342456486 116605774412186938) (.w4 177268992204544930 306037080870688290 112240477185188954 102389256751223294)) (.seq (.w4 100277378214726426 96336711360383810 63264312130864910 162210716515108610) (.w4 197670408887931398 62559727065703662 108723160910864854 350516204512158298)))) (.seq (.seq (.seq (.w4 55381127438830371 242711288549936898 162345643096089838 350511634774560958) (.w4 85078352267089443 135178643366250987 319688260791503338 242706744394189070)) (.seq (.w4 101403278121568754 161224093720708846 329124106537346286 199400533388364886) (.w4 247346610471636653 126600657208417006 163753026392363570 62420170699508298))) (.seq (.seq (.w4 62701297877976810 16823050027337458 162063442247876610 238807030292750982) (.w4 135188783630061273 81563458406255666 167548467588171882 111113671144701958)) (.seq (.w4 150945902154423318 89581346280116742 197670550539929342 62559727065703662) (.seq (.w4 309414686161576406 227333515878146694 100138586612500750 235250260292338298) (.w4 111817397239620934 60732459044641410 309414428442298034 310964426499884014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 101404188664858654 63545915955545838 332639086154417930 304768940204820990) (.w4 328973881226236390 35441359334608014 244817085115467193 256079735029567334)) (.seq (.w4 157697895551411122 102956540100807314 112668273123856046 274650125517136198) (.w4 209632614345933058 87611738724835930 331094572922374542 347836020365397866))) (.seq (.seq (.w4 310964477867790846 103093120155982578 63545915956070142 162210716515108618) (.w4 197670408887931398 62559727065703662 71947294810582 350507537340507270)) (.seq (.w4 293657915811859095 18792580136111106 149821805976422838 175999425424204374) (.w4 231583547930509898 111119967566759218 163471203613742338 62841210644533806)))) (.seq (.seq (.seq (.w4 162210716514984406 161219399403901446 17241920741900734 4724199993711346) (.w4 162069369302745090 350507361243832966 138418118283139511 62559727295601078)) (.seq (.w4 62841210644531994 304768965975411378 4724199993709030 162069369302745090) (.w4 133742867078521478 126597496301619614 233419032303969710 138566419209587246))) (.seq (.seq (.w4 138702573709758302 309414720390896054 99998222752621322 63545915956070142) (.w4 155730951034046218 17243793377919522 4724199993711346 162069369302745090)) (.seq (.w4 20587096057389702 46799078372868106 222584058241813618 34983421410609866) (.seq (.w4 309420823605092958 60167125384236898 150945902056638130 62841210641650182) (.w4 113092723198861782 310964233047319106 326584980846913258 122096400723542378)))))) (.seq (.seq (.seq (.seq (.w4 217512818457381994 76914925334239074 65798201127930578 96618203517487898) (.w4 161224093720708846 328973881235935562 162069369125538958 61900007409918554)) (.seq (.w4 43990075200970969 259455334616203526 309558460099268446 151091136523609750) (.w4 69878145248334374 161224093721233150 311103776597149118 332643093213937798))) (.seq (.seq (.w4 155594710108672510 350514121709654346 100137164748007063 167273185855082202) (.w4 345023409576941670 138419548278164178 347553089418494554 116605246294921062)) (.seq (.w4 95359065092596362 162069832877935758 62983077839315590 62278243509667578) (.w4 332639086154420550 304768940204820990 70881997165030 125010897918043270)))) (.seq (.seq (.seq (.w4 108018193522828022 162065533757629530 62983077671536374 63404177771529978) (.w4 350510140135514582 168254482941777659 122514176514270370 156573421673194598)) (.seq (.w4 139406798069633386 113084420933618942 68616932533932542 66078168544381614) (.w4 63264312129816302 155730779235354370 332642487708746274 70512915321318))) (.seq (.seq (.w4 260682871779697798 109706394959028830 122515374805818478 111959637864555622) (.w4 310964082729488582 304768948795017038 17240928896356838 70512915323634)) (.seq (.w4 350507361172792454 28226063634174307 150805164545874022 332638051074642114) (.seq (.w4 72020207927774 217935738502358150 306037081100854046 95351991439795606) (.w4 156576771642953594 156610246660133374 0 0))))))))
def a14 : List (Nat × Nat) := [(634,9087153404207741840741161315459136),(191,1008919029896020041),(432,40047557422797279454891188296138219565),(677,41874840177180141990359778056458338349),(1112,38007620188764779709939995685123354559442025512447758805254708050575003151241235637633457647077662731)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63404177827633905 304768948795018010 71856968241482 309132687153243270) (.w4 60869610256409838 178529168805439210 9228813447269638 208222636826102870)) (.seq (.w4 108016423992631382 304627253695683134 242711288549937506 62841210609010510) (.w4 15702381256974806 52425859039035870 91553092797269578 328973881182462602))) (.seq (.seq (.w4 26953086613128122 256041455241733790 216807623682100310 236371908167409750) (.w4 304627253695679646 21182849716653310 162069833142567866 62982961875198598)) (.seq (.w4 63122694200952570 15692373977932246 56648438973268514 109989794167324674) (.w4 26961380463151658 329081291120382438 108018880716937234 1765916718211118)))) (.seq (.seq (.seq (.w4 114636076813976190 96201480251576830 161224093721233150 70512935375174) (.w4 186235661017490566 344317656376482070 310964078433733986 328973881230820550)) (.seq (.w4 162069369118590650 209348609630967547 42435954242558758 252978931719012602) (.w4 162063828738055278 162345642908258494 62982961875198598 107739467504879354))) (.seq (.seq (.w4 307585613212919530 327429088836396686 221453850498370650 2044449838013222) (.w4 156576771645055206 60872968827110270 162069832938103378 62841210638113522)) (.seq (.w4 96336711360383562 63264312130864910 155590213545690882 56647425635848522) (.seq (.w4 350507537541562370 120550658994898627 96198671355943574 294778086065243902) (.w4 131243766093775490 328973881226237190 62278243498922314 111122290987704790)))))) (.seq (.seq (.seq (.seq (.w4 242710833178418286 155595444682952330 55387306920093418 330385826009124454) (.w4 123080493502499438 114637859009927262 256075251241784778 130965267435160954)) (.seq (.w4 64952423423742462 92114603890116546 155594594187282182 162345643096089838) (.w4 4719625885520062 324938373162795010 345443895630958449 242706396737775162))) (.seq (.seq (.w4 52425859039035838 71153144897668682 162059362012302582 328973881226236938) (.w4 63264312379778286 62982961794057986 350511634917820154 122231464570033611)) (.seq (.w4 138980226126905802 104784542848188430 234964498883347602 93107776602446898) (.w4 338969691892812886 162345294941594806 96196081477685770 92114603890116754)))) (.seq (.seq (.seq (.w4 161224093721495302 109989793895878982 21182016573211114 162059362012302582) (.w4 328973881226236938 122205670093432046 108016415469537054 338972595224125878)) (.seq (.w4 21186500401766466 60878878935417786 150664427263167542 62982381889062734) (.w4 332637973896693498 328973881226231942 261949509174887166 306037798169285038))) (.seq (.seq (.w4 64116433780941846 242706396582192550 62841210612418382 72560326552527318) (.w4 39344178081801962 633333973590158 20477942377676806 126737430435922486)) (.seq (.w4 150805164593715630 62278243566424578 64953643162339150 161224093721233150) (.seq (.w4 151091140756046314 119387634676335586 224549984946168898 20759151065240694) (.w4 49892691605389322 111120061986053450 231306844759991382 122230570921435906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150804387106069782 92114603890117294 161224093721495302 17243634725753158) (.w4 70512915323634 34977876791993478 162068085090755174 295873381376790714)) (.seq (.w4 9219647957830654 163474510673157570 309843027620860462 295946450395931270) (.w4 311109248422186229 51721171161780734 131210519980998658 197253509258354450))) (.seq (.seq (.w4 112943842618181406 62982008266888990 290557464878450426 235527685081075898) (.w4 163893794020331146 332643093213937798 344003626709357054 131245522682448982)) (.seq (.w4 161221972209501522 114632898426242494 163473999517784614 328973881182458418) (.w4 315368223799190766 49335123350853273 244679938273906278 234398675653824090)))) (.seq (.seq (.seq (.w4 240175140385399894 19071929096409446 120551281751949946 114639551292970470) (.w4 261986801097710118 150945554176217598 65797509778838054 63122694200953518)) (.seq (.w4 51721342655074630 107881639534854146 64960502320800358 161224093721233150) (.w4 1765825581917930 210620272122596374 242706787425915390 304768948795018010))) (.seq (.seq (.w4 70512935375334 120512495201100934 72552372229710598 129974302642742534) (.w4 4724857166041574 310968936197980162 118542170364119594 16116648109742238)) (.seq (.w4 72831665364078382 216948094682991542 19495533115284530 111817457369162854) (.seq (.w4 162062514521841418 62983077764600326 63404177771529978 332637806259282390) (.w4 107885324310480386 309834648054342238 65487740731728518 49899396150269114)))))) (.seq (.seq (.seq (.seq (.w4 159254473303858286 62983077674553534 112243067132249850 206397914381002474) (.w4 111253265867146126 203021641881161082 306038738741700154 105486920100815962)) (.seq (.w4 63545915987135630 62559727065696010 107881639281234250 304768948795017014) (.w4 34977876791986730 17249965487366758 197253084063013618 243556263085015174))) (.seq (.seq (.w4 161222788280553266 162345299480089086 125654089485718018 307442879496654637) (.w4 333482265555698206 136871040850929202 62559727132806362 64953643162340014)) (.seq (.w4 112247447773579006 161224944354134570 309834648054342238 4724200178786950) (.w4 242702325108637698 208266995253843430 49892034701761709 210621466118130942)))) (.seq (.seq (.seq (.w4 344042967313094678 34982888924449730 197244116353229406 309841575781147218) (.w4 162063828812498626 162345642908258494 62983077839315590 332637973896693498)) (.seq (.w4 26961268506165382 216957014207735530 100003475305334906 161224093721233150) (.w4 216497437944390894 108862781665378354 333487569885667890 163471594365068842))) (.seq (.seq (.w4 62983077839315590 63122694200952570 332637801964315094 91559775661260934) (.w4 15103719900519702 172903419907212074 126033953623048242 108862768743914034)) (.seq (.w4 162486384703640062 242711288551510566 19211137463821550 108729749240612354) (.seq (.w4 253962054015589486 341503219056092906 298295393741374350 1768545195072270) (.w4 150945902023742370 62982295989717094 15702381390661370 69173794))))))))
def a15 : List (Nat × Nat) := [(2102,7464357575665050094071348348690448),(1401,596755108576855352085003485229),(432,7564065885815445643337),(1861,72846082589958615302668361),(2240,5192893613643404488434010320011309),(1726,180356337664375563131456319892664846233607885979910189),(527,525584876178733379615304856019279073602665796057197741321750707541742366587896236022213984267)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108729749240612925 242702333548499626 327851370238903642 74284906245722542) (.w4 109705849593859449 62841210609799678 350516866054300118 56224689085392363)) (.seq (.w4 186690544216644366 17523288534751994 159254473303858286 100001392437170362) (.w4 161224093721233150 56648151193420222 243549649141694466 162204909714870066))) (.seq (.seq (.w4 105486920188367038 162069369240363778 8802480938657514 121386146013320938) (.w4 256079580369848934 327430836971706386 113085791098837754 261987011655967490)) (.seq (.w4 150805164568290974 310964434916937922 62841210638113522 90003558745180850) (.w4 155735331675113206 60879003199800906 26961380463151658 226913639875285478)))) (.seq (.seq (.seq (.w4 23155163078396898 327431601388850198 111816469266635314 347835990297484734) (.w4 73959502419399166 63545915955545838 155730951034046218 71088169100526)) (.seq (.w4 307975735928497286 71848637544339626 242706744534961530 328973881182463214) (.w4 226985081061704446 2044226258668921 347836879537242162 26961380401287678))) (.seq (.seq (.w4 177268857962604266 226942432006969366 112240941127508738 96336728540777242) (.w4 161224093721757454 108720532550521162 119390198771812034 161218600508269294)) (.seq (.w4 177304747797713406 163471594235302705 267866041373498098 242701861122278286) (.seq (.w4 280422968564098794 327851391667608598 150659784319110230 162345642908258494) (.w4 62841210643882630 70684574425558 242705266862662790 350511660713577726)))))) (.seq (.seq (.seq (.seq (.w4 116883324037797615 356279080151616714 206533198424377714 74242532057224714) (.w4 113648981444991494 72837059961490598 71285751974660106 62983150853755390)) (.seq (.w4 62278243498919674 332637806259282390 51721342658084998 350510011442724866) (.w4 60729731800926231 100138113968839790 102392473616065622 92114603890117294))) (.seq (.seq (.w4 161224093721495302 328973881226236230 350516866055081778 133069930534048543) (.w4 136735444477873190 356282206769318818 163610678168588010 328973881228464686)) (.seq (.w4 332637999510132234 62278243498922314 172238198141034966 6546064893870401) (.w4 46804189262577674 104786780473855790 327853929905065102 257202443734688906)))) (.seq (.seq (.seq (.w4 198515482226917666 8382077629697698 308004055611808262 72270871489482026) (.w4 242986806526674938 162062514296393514 162204561822388410 310964477867921926)) (.seq (.w4 62841210638113522 304768931614624250 332637806254035430 52426292822474886) (.w4 350516754235065858 133069754299090967 11470446756695090 145034403559051434))) (.seq (.seq (.w4 160937726852927506 144049258314797086 143767796222595118 143486338425491514) (.w4 143204872038453318 142923409946382418 142641943559344218 142360481467273318)) (.seq (.w4 142224631781068914 330667558667489398 148411527844924510 12184283289554734) (.seq (.w4 60738227077448138 51580304514944142 41029459843551358 147986974436295826) (.w4 167837269793250446 146300010178613918 198516844027122290 163753017791548550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62982961875198598 62278243498919674 66359660701485266 146017070520404538) (.w4 155730534278828358 197670748185235650 62559727065703662 71947294810582)) (.seq (.w4 142079483234821254 141656609341383146 141093642207563702 140671416987619238) (.w4 140108449723387802 139968042966519686 144231437942460938 60316603071270265))) (.seq (.seq (.w4 332637973747142450 290562584195696062 134021674694414846 107459839259912018) (.w4 10069750571013934 216809496128979226 256075251245716122 105770435299050874)) (.seq (.w4 150804829525445554 64953286547415686 79448212757743386 197670550540453646) (.w4 5701777449748990 162068084851540262 62982158780141754 332637973896693498)))) (.seq (.seq (.seq (.w4 51723292791865402 10108611711926274 89022893177507317 51583637437743738) (.w4 257199265400029466 344037925021490286 2042959184199966 163753056457003198)) (.seq (.w4 62559727207916166 62841210638109170 10354356699472342 290562584195696062) (.w4 144187882685141502 10108611506800662 167555163549666665 120119457355204254))) (.seq (.seq (.w4 320108845444302050 260019942222535810 105770435283324310 150805164532894642) (.w4 163471547120554178 304768965975410898 215789489895051750 34410593159155882)) (.seq (.w4 358425802640754 41166967440998414 17531414450603346 111115646761638962) (.seq (.w4 10066465211885098 62982760011735686 332639086154286842 304768940204820990) (.w4 328973881226236390 150664427209821154 350510032679014402 111120096384155935)))))) (.seq (.seq (.seq (.seq (.w4 105348592391753154 119978771169086946 150804816686154014 89586818298876418) (.w4 71947159011622 144195055239898246 62982158591526934 332637973896693498)) (.seq (.w4 9084526929094378 125049396707007554 159245003090371554 325036620518333550) (.w4 64116433780935726 144195055149589926 65802182617534974 62841210613598110))) (.seq (.seq (.w4 162210716679872982 161219399403901446 60878586655738898 144231438132118270) (.w4 111118459772673133 216810273676920510 310964426360820710 89862804076432046)) (.seq (.w4 63264312129816302 350511634917820162 256776842712355815 136869047864206826) (.w4 72097778307582 12746141167756422 198515697076479630 62841210638106910)))) (.seq (.seq (.seq (.w4 62278243501541882 304768957385214522 332637806254035430 290562584195696062) (.w4 10108611545862654 107458739875946297 121386541207717662 96196167377027358)) (.seq (.w4 92677652627654398 63264312129816302 155590213545690882 328973881192424686) (.w4 150664427209821154 195699610399778538 1485622963277090 495843293462574))) (.seq (.seq (.w4 41169067766650522 323212968545813882 159249598650981426 344042967437872214) (.w4 198513442293487602 96196381919224454 89862804076431426 62701297751885550)) (.seq (.w4 332637806392968946 150805173168580390 71947294806210 150664427209827462) (.seq (.w4 315324565439971614 242701860970890946 209317901892920990 216806575422245978) (.w4 111112734841838318 47922538805133318 245130201314303174 0))))))))
def a16 : List (Nat × Nat) := [(2426,4564049774271522311574506227343405),(1612,41874840256427649088805546219023106094),(2240,72845344697666120689721408),(1259,594273484366548438962009612333),(1726,10035537722991083520017),(527,7464313009824078722388153772277789),(517,39881403923324166668031819269563482157),(869,2256025768859131745424221484901018600974328726090363953180),(1024,4158389196753466960248856428150816),(71,2509112899610164786414247034432268990503297057),(1413,2821323332389187825060032195402210029187842072),(1741,488934392550892866861223878620749434809787055714641536579429580912349655418738668173197885444)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150805220402862901 310964477866873350 304768948795017902 350514121421951462) (.w4 119566462947728183 326627222867612134 32025614808195285 245104302498579810)) (.seq (.w4 242702054231184918 51721540528968006 108729749240612426 76213947857838146) (.w4 315324565439971614 350508572646245118 254524024928376343 120686092112298962))) (.seq (.seq (.w4 314481656722823154 93102682771227122 188804475348126806 122374525652903466) (.w4 310964473605849514 96197197963008754 62419904380077822 162210716514977514)) (.seq (.w4 197670408887931398 62559727065703662 51721497419653590 290555811338584066) (.w4 144185864050512382 26953086887069718 295167769789671070 344036572106792078)))) (.seq (.seq (.seq (.w4 150663297460934642 89588901219471550 328973881192415526 162062879302683618) (.w4 62841210613605006 242711949974118870 42441377653171946 60307493406317698)) (.seq (.w4 198936101363846278 328973881230823934 72836050427257486 69886778005201666) (.w4 161224093721233150 10108611462243566 107461655999091869 93662755178742186))) (.seq (.seq (.w4 290556944912944118 310964078434520034 62841210638108574 62278243501541206) (.w4 15415503211405782 315324565612068866 350517329785718466 136733236782075907)) (.seq (.w4 104782347959214290 344042812772650126 106897937202357386 308011172307338578) (.seq (.w4 198095202509066034 163893750952427570 67913245092155942 92114603890116546) (.w4 161224093721495302 51721171161780550 350516754235065858 51583611837522483)))))) (.seq (.seq (.seq (.seq (.w4 215540968846860782 159249598568799342 105352509392096342 89588901220913702) (.w4 62841210617792614 51731178275938774 87232755330646018 48485041882996949)) (.seq (.w4 264630689483791490 115476159331238762 112100800657036986 279862708503907350) (.w4 87190445357602058 162062510152947642 75653806814335538 304768948795017014))) (.seq (.seq (.w4 51721171161780710 108723156772126722 343021466473013810 51586579563225582) (.w4 343752820738560346 168116051896900718 333484082273653166 163469807588943410)) (.seq (.w4 102388831613030958 62841210617792310 304768957385214522 51731178270691814) (.w4 350516114591252482 256075251246074287 235242838532099038 87190445417890438)))) (.seq (.seq (.seq (.w4 163471594365063654 51721171161780550 350515736634130434 216387331038025735) (.w4 72097694548026 216359174357197958 343051096053847550 51731178351825406)) (.seq (.w4 343093509160632322 106893573598553333 85930327670458990 117027037647536774) (.w4 163471594365061550 62982158716314246 63122694200952570 332637801964315094))) (.seq (.seq (.w4 308014032751755398 87232755343761618 30759217923296457 167551504225862126) (.w4 22316935995788462 235245334171421782 48489848017984642 343050288782837426)) (.seq (.w4 162063618322014418 68611460515175154 63264312130340606 332639086154286850) (.seq (.w4 304768940204820990 328973881226236390 26953086887069718 122199725858694814) (.w4 216244201214515710 105348592391753478 96196167170857714 150805173168580390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69885661404795074 161224093721233150 350511660713578282 235952233962313715) (.w4 23574115578873178 350331513399083066 113088870518556130 344039179048779790)) (.seq (.w4 43981760087262518 256079580498037846 2040949161525918 242706744473751750) (.w4 112951873891272266 162204909714873098 258017694248669374 111116376699633922))) (.seq (.seq (.w4 339117486026329134 139129699674163814 311243281338800114 68611533696469986) (.w4 304768948795017154 162063386208178662 4126071254754542 310120774439472150)) (.seq (.w4 95917368067301870 163471594294158518 74382698301294694 63264312130340606) (.w4 4719454230087426 159254967427989506 332637973710972166 212695820656779910)))) (.seq (.seq (.seq (.w4 215546071507995670 167835745042370010 105352187107283626 163471594343699978) (.w4 64952659504341638 89862804076431426 161224093720708846 328973881182458186)) (.seq (.w4 116741800405041918 242712413990228478 298302432215934698 64952659569218466) (.w4 304768948795017282 133881933824592914 254952632419813410 239751458972575410))) (.seq (.seq (.w4 105772037427633058 333480891318471822 176846646644905094 122233830814453266) (.w4 107884912195212206 162204561822388786 63974678339981830 96618542829340522)) (.seq (.w4 63545915955545838 62559727065696010 304768957385214522 70512770617830) (.seq (.w4 136589050416276614 332637999491383346 144195055339248370 315332957696886806) (.w4 126704334803371714 191195200188651514 17523288546279946 306041483278226078)))))) (.seq (.seq (.seq (.seq (.w4 62419333150477398 19215587329378026 116741800584216578 32025185581732350) (.w4 280530130402879134 267898050404095722 111819385603038318 32022909244614194)) (.seq (.w4 150805138798480786 72097478148258 116741800302945414 242712413990228478) (.w4 326269814118354054 15133147716327262 4157753929695862 306039778167950302))) (.seq (.seq (.w4 69885652850905650 73115077321754366 96336711360383030 4719458300266254) (.w4 136595771934966198 242712413789159474 162069369112569014 63122694200951550)) (.seq (.w4 107739295572500950 341644119595001578 4152793161731806 106890652862979426) (.seq (.w4 167553939258281734 73123169286956290 124766405812490922 1765740739105710) (.w4 144189725375663350 162069833146501142 162204561822388786 63550382815777286))))) (.seq (.seq (.seq (.w4 62982158554171146 63122694200952570 90011775142531398 161224093720970998) (.w4 26961268506165382 329089056421250754 257200979150837158 349667540546161754)) (.seq (.w4 119557451989975278 150664427053321698 242711288550068414 304768948795017902) (.w4 117271736217833958 296330042555047414 150805164458976894 37516692027936962))) (.seq (.seq (.w4 328973881230820818 350507674730564662 17523288553461131 117586234014506430) (.w4 72832610329759058 162064137830736466 332637802040201410 19211146058989794)) (.seq (.w4 350516754235065386 319688595980584983 100142572115134690 178670482872012658) (.seq (.w4 349669035340926642 119419566574600430 150804816686157202 101408767320723970) (.w4 123307758 0 0 0))))))))
def a17 : List (Nat × Nat) := [(1741,2256054951575762854894935219313950534191653564703144386586),(2101,940910596869560737364294606877),(167,702372050876302788103994866792568633557003),(1464,189337630913431841685138718809136376930666396153683980),(1518,326705137768408165127880601195247265456192),(1256,571990564323597978855049134218),(2240,7564065884712913674304),(517,22016377529280554703032372568329131485940853088288),(940,14881735672228444927891270549512732374858731219607856538410446586269507616)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63264312195090153 350511634917820162 120830132711755443 109710930556160058) (.w4 117308435425991186 294915688209913026 89863414054060990 189367043021407982)) (.seq (.w4 111958534005261758 327852929094590650 49336304465026886 37510580289478878) (.w4 328973881185468710 62982098505639150 350511634917820154 109851663532859207))) (.seq (.seq (.w4 356279213285117362 123920314343693182 281689744512323042 161363345195869286) (.w4 22594145816348026 71145023132475614 242705095123077126 304768948795017522)) (.seq (.w4 7961819392184806 71947179589926 162068084903584902 327252068843983034) (.w4 111260833786694742 310964430611353786 92114603890117294 161224093721495302)))) (.seq (.seq (.seq (.w4 178635097911923014 306007081519349998 64394112115872954 162062956872535522) (.w4 62983077674556146 155590213545690874 328973881187706094 350509049168202722)) (.seq (.w4 127016255491837363 139411153173551214 125051879201115062 64116433788150266) (.w4 99995993496948146 37515841456899838 290555811338584066 309132115958370814))) (.seq (.seq (.w4 350509049213822190 225957428736462259 304213368999185514 162064137757597926) (.w4 43002709653262522 243556263085016650 150805168873738434 95395529378170554)) (.seq (.w4 105490184554352093 216947373068067458 111121586701406638 163753060741485054) (.seq (.w4 74382814240512754 161224093721233150 54114150550283502 31457163268521986) (.w4 13866230176524010 156719368970901610 203017239394585314 216956882386096750)))))) (.seq (.seq (.seq (.seq (.w4 62278243641262138 62841210638108494 155730779101667798 162068084900832494) (.w4 350507674745376954 329542526543104715 97182897228945514 62983077674551958)) (.seq (.w4 108724458124674810 150664427209821154 332642487728015382 350510479359021542) (.w4 111963567608993899 93671306397682774 60588448866962422 309132227602094858))) (.seq (.seq (.w4 150945558458862710 89729638707958274 332637973896693522 328973881230820550) (.w4 327251789671106582 49334685397355606 122234247681349130 62982961875194366)) (.seq (.w4 62278243498919674 304768957385214522 332637806254035430 17386823340500714) (.w4 150945558349159490 350514121571242498 330668843083666663 162063025455695654)))) (.seq (.seq (.seq (.w4 92114603890116546 161224093721495302 81845649600521962 106189705699986758) (.w4 9788735282292314 266777953267557938 256071875198386426 22590228795301238)) (.seq (.w4 281691827576840414 242704536739577914 66781855986158546 63264312129816302) (.w4 332637802098001666 150805173168580390 16818445688705218 112951873891272126))) (.seq (.seq (.w4 162068084903578642 72835689699938490 61014959399347946 325036620362882158) (.w4 89730497609934394 62982034076537342 332637973896693498 72841689710003646)) (.seq (.w4 123323963613185810 162062127795344614 162210716679868742 161219399403901446) (.seq (.w4 51726805954137106 186234647385145346 344317656376482070 112802946015103990) (.w4 161217015615916534 56648151465136314 139367521869561858 337001596085934434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14435683681635654 219483929172446206 117030396331229234 310964469278249470) (.w4 62982158579866354 63122694200952570 119602377496142294 70868762339380373)) (.seq (.w4 267897285876712794 162062686116053050 15692472927064258 31464868133536290) (.w4 350514121520652730 237924959716937443 113930456451195334 303785959636928498))) (.seq (.seq (.w4 332640460549852158 72097517339690 150948388804437126 60592090945491462) (.w4 174136729554715518 296467004841198194 356139609556715738 317999870476625306)) (.seq (.w4 196120909209999714 113930521152260514 163612276032476390 62559727271481902) (.w4 62841210613598894 92114586709723722 352627077884741382 150945558469743106)))) (.seq (.seq (.seq (.w4 119565767097516510 70512675981866 332642487768392838 108721932504601062) (.w4 106900143821006570 1768064093457494 113649183523668606 163893750933427654)) (.seq (.w4 69878235516178982 63264312130340606 119565767328597762 70512675981866) (.w4 332642487768392838 108721932504601062 225959720958797546 216816088861318254))) (.seq (.seq (.w4 303784778555656806 91559170182153914 96203563161422966 63264312130340606) (.w4 155590213545690882 54114876389532910 108729749240612426 36630581319370774)) (.seq (.w4 198372996706534166 116889461360757142 199640888384883618 356286995857868858) (.seq (.w4 111964486787206230 198513648312586730 296041996372215494 162065915951385854) (.w4 96196601105158658 89862804076432066 161224093720708846 4724857160143174)))))) (.seq (.seq (.seq (.seq (.w4 328973881228461098 350510363391495222 116747139035998095 70512935375358) (.w4 188239913731073158 352627928380412830 150945558469743106 328973881182458342)) (.seq (.w4 113652696701503895 162067818805660054 67907747302808306 304768948795017154) (.w4 70512935375334 329119725537141894 199606010174050630 96900696518758738))) (.seq (.seq (.w4 117028614012965203 327853088141939026 256075251245720790 294778090347629678) (.w4 162062785087210114 62841210774557186 304768957385214522 4724857160012262)) (.seq (.w4 119558719309807618 116928365399051262 202736438850162541 119419021205120362) (.seq (.w4 1759658842459610 162062780735488638 96201480114213426 92114603890116546) (.w4 161224093721495302 115443570503388158 242711288549941710 55387160713340650))))) (.seq (.seq (.seq (.w4 132752327062520742 135463442674951530 106894694450138562 233131703161127030) (.w4 156010703569754650 331798634244412054 111964486783149194 22597362794431866)) (.seq (.w4 163893750955843806 62982158716310054 63122694200952570 352627928374387158) (.w4 150945558469743106 72020163498470 119461639958242438 111122329543839501))) (.seq (.seq (.w4 125053073196257442 233131703315923062 139122578525592090 116885771963796802) (.w4 163893751176432638 69878235516178982 63264312130340606 332637802098001666)) (.seq (.w4 150805173168580390 51721171002134722 119558719309807618 330385382783297258) (.seq (.w4 233416386568462122 1759345422180398 116748921550733950 112802057018352058) (.w4 315324565417043854 162069832909523986 56726066 0))))))))
def a18 : List (Nat × Nat) := [(940,68009641239048775287939145),(2001,703197093815554634959944917003),(1541,22016377544252978847595751596510945823295411568652),(690,180358164686408376528309920587408906776855226108592157),(1337,94905362641541623326285853),(393,777464731423591764942477672474),(432,191722073202436189316489708605215218112858071436587648162074271755)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67913244954789569 92114603890116546 161224093721495302 19210811351699782) (.w4 26961268506166718 48491530522044138 72275626018278698 150951571373361146)) (.seq (.w4 136877246911683314 108724307787589154 155595401905901290 63122694200951550) (.w4 96336728540777330 90007656143849230 161224093720970998 107040392883937970))) (.seq (.seq (.w4 244718004644808386 234126804222813153 347133754637880426 113084051699345030) (.w4 244678242006798122 242712414003990250 62841210644531886 155727965807119026)) (.seq (.w4 150805173168580390 62701297877979330 328973881226233586 63264312216724678) (.w4 343474017470711554 26960096130179762 60872230327226554 244718004803670526)))) (.seq (.seq (.seq (.w4 8382056072289053 72272404790181946 150945902016530426 265047580754647794) (.w4 200491042746993806 129980525882707322 343474017504926506 310970095823824070)) (.seq (.w4 96195982462229234 63264312130340606 155590213545690882 290562584195704046) (.w4 312371453192245758 312553473937837026 111819385751541401 111122291142890918))) (.seq (.seq (.w4 125189739218410638 309140375225049658 162204557527290366 62982961875198598) (.w4 62278243498919674 155730779101667798 71947154302190 274624447291663494)) (.seq (.w4 257202448052454306 125055366871590546 162069639709396378 103097617180987578) (.seq (.w4 63545915956070142 63122694200952586 162345643096084806 332639086149963966) (.w4 304768940204820990 328973881187701222 119670432502975506 243693581876402694)))))) (.seq (.seq (.seq (.seq (.w4 17523288631878262 161214855437552746 10354356775358658 328973881195954622) (.w4 274650168517921790 162068084868057062 216992719359119546 199924347536215401)) (.seq (.w4 122656301068657862 62983172253489174 63122694200952570 90011775142531398) (.w4 161224093720970998 108026061798834402 350508885922220026 135320093952088087))) (.seq (.seq (.w4 331225741444849086 216956246539439578 71151182021596422 103097616991979514) (.w4 63545915956070142 63122694200952586 162345643096084806 332639086149963966)) (.seq (.w4 304768940204820990 328973881226236390 350511312662372418 323206315912239127) (.w4 256076719978521218 343754706469588110 64397492255135294 99996294277172218)))) (.seq (.seq (.seq (.w4 62841210617792450 304768957385214522 51731178270691814 162068085107523586) (.w4 60878500890611898 274695089837507326 200484797758382153 344324184618378438)) (.seq (.w4 310967862465595166 96196081246340854 63264312130340606 155590213545690882) (.w4 71947454452042 150664427209827462 26953086884452374 119670432502982302))) (.seq (.seq (.w4 105492452119093766 243692796027800466 335739283887039810 111816469266634378) (.w4 281686338743241818 150945901917831534 62424482909196842 62841210638108394)) (.seq (.w4 304768965975411378 10354356694356454 72020176994750 26953086795457670) (.seq (.w4 312518208160465790 200451564680579198 96195982462231750 63264312130340606) (.w4 200526433295206146 200484295415237321 332637973896696318 26953086884452374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203059708196497054 256079580305758013 138987974456444250 135322266903183606) (.w4 331225741444851242 151087889526885778 163612284598423742 62983172328591918)) (.seq (.w4 63404177771529978 155587219728566842 62701298003678706 15697150120494834) (.w4 162068084851540514 26953086795452602 51729408775619454 347842239751454722))) (.seq (.seq (.w4 83391004677613290 181625987309045198 310399981672142022 56651784789104194) (.w4 62841210609804710 107741443215794646 150669520770499782 111120061794427526)) (.seq (.w4 310442411705968186 185568045753768337 308292037703312186 306038528340468342) (.w4 203016685313009210 274652650971010310 90567509690750998 62841210644531930)))) (.seq (.seq (.seq (.w4 92114586709723722 155730779010303750 62701298003678706 51725947139458802) (.w4 162068085107523586 107040392714453758 90610455035840194 290975897720129249)) (.seq (.w4 31315111310860706 122515799821845082 310964087024455314 62040744713198322) (.w4 243690562635632041 267894343852693554 242706405172117562 19211146058999022))) (.seq (.seq (.w4 350507674980515842 339388730476236059 343613719700900994 331236006190187446) (.w4 119979234976146014 31458430089760158 151092309049018082 62983172328591870)) (.seq (.w4 63404177771529978 155587219728566842 90011775142531402 161224093720970998) (.seq (.w4 62136745735553470 107040392880521218 108018786415216322 26953400193320954) (.w4 341503519535376106 329089855268524542 257201211079071142 150668077943557210)))))) (.seq (.seq (.seq (.seq (.w4 242711288550068414 304768948795017902 195037671124177382 161218609309355493) (.w4 62040744918454782 194995529205222813 162064138044245730 70684734067014)) (.seq (.w4 122205747402843270 62146023023381786 108018214960826342 71947454457502) (.w4 162068084857840774 90574110871847678 309136011483449063 332637973896696318))) (.seq (.seq (.w4 21189866583598826 188944087598703830 96203563172046370 63264312130340606) (.w4 155730951034046210 328973881226241262 25271352691107562 8802482017730838)) (.seq (.w4 151082649381575150 163753060741484734 19211146058996466 139404221311419906) (.seq (.w4 191617262470765766 131241970775949802 343754766424023114 162344732552668342) (.w4 92120092952171046 161224093721495302 71947454452038 150664427209827462))))) (.seq (.seq (.seq (.w4 318000612448511722 8801567152999350 289852274149885110 21187642756240694) (.w4 200484561628365290 150945558469480646 242706796015587846 161224093720970998)) (.seq (.w4 31456480080241902 328973881226237190 318000595312420586 42432621271390014) (.w4 191059986247654422 17240989024583738 179373925663051154 151085733195486470))) (.seq (.seq (.w4 163612284598423742 63264312297853486 155590213545690882 54115142691005678) (.w4 162068085107523586 139087863684075706 162062819293469902 224128329802163438)) (.seq (.w4 83395545554294894 289859214707853174 162065336144429658 62278243476768670) (.seq (.w4 328973881195958598 109706828617812982 62841210609804710 242702333701988822) (.w4 61572442 0 0 0))))))))
def a19 : List (Nat × Nat) := [(432,923347886317494345),(2220,7564065884714121633856),(1424,116972981972684183604666528),(643,7564065886365201604681),(1385,3167012107550338346487790862225917902795825181),(440,4564057205842796228099737278554142),(441,7564065884715195965513),(838,596755108576972493508232314953),(940,306288195753149377813074525697010695675949),(1274,343042014552076619288490291745623871397933),(469,6654041816907937970231605386632234439422518554433662936672510594345607213)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 344317656199535725 290378640736457190 325184075247068718 179375707848909370) (.w4 344317613491031126 107737405952558878 312510356762332850 347835969063428782)) (.seq (.w4 68611533610750462 62982613828699958 63122694200952570 90011775142531398) (.w4 161224093720970998 26961268506166718 139649361938548418 332637999510135442))) (.seq (.seq (.w4 139267160097722163 331095233301418494 62983172390457218 63404177771529978) (.w4 155727957216922170 62701298003678706 4719626028779250 64996232170504194)) (.seq (.w4 162062789310877489 70512935377650 122626405089748102 312369052397019798) (.w4 332637999449055890 108026061798834310 115763999644623539 70512935375358)))) (.seq (.seq (.seq (.w4 108018004541383814 60871551722530462 9084303872459518 115478586073877634) (.w4 238482854627576686 116751855104632254 219481073191685378 347834684868207282)) (.seq (.w4 62983172328591870 63404177771529978 155587219728566842 162345643096084810) (.w4 332639086149963966 304768940204820990 71947149054438 84796194332550278))) (.seq (.seq (.w4 129946648564796414 130011200630891146 129980603177703593 350514121709658726) (.w4 235808331167598391 211915852942538 78469097805122754 109707992642948146)) (.seq (.w4 116746516445858930 103522715888461158 117032655648007714 102391520125194758) (.seq (.w4 62841210644531962 92114586709723642 197670554835158790 304768940204820990) (.w4 109987925585105382 114631330674052354 64955296756865118 332643093213937798)))))) (.seq (.seq (.seq (.seq (.w4 339389016975451882 104222778171395182 116744540782143014 331228696088089862) (.w4 114634259841745498 352619759304120414 242706744647551998 63545915956070142)) (.seq (.w4 63122694200952586 332639086154420550 304768940204820990 51721613238014438) (.w4 60869786506297346 125161573960714602 117164012962256610 163471594365062966))) (.seq (.seq (.w4 70512935377650 206155932811994246 198516517613151601 347836303927744442) (.w4 89862804076432242 63545915955545838 63122694200952586 90011775142531402)) (.seq (.w4 161224093720970998 352620364848759550 261987014849439466 161224093813642818) (.seq (.w4 310086162598667502 330665991118328238 4162255264614794 235524880505179622) (.w4 139263320453218354 163471594365062966 69878471739384454 92114603890116674))))) (.seq (.seq (.seq (.w4 161224093721495302 51721171161780550 350513005034930178 22730584002826039) (.w4 136586262905946162 339960905862548698 206114233155527874 242706744647555002)) (.seq (.w4 96336728540777330 63264312130864910 197670554921273090 62559727065703662) (.w4 70955157365206 84796194332550278 329085955454871334 289851715672021010))) (.seq (.seq (.w4 233132334509526430 200484153601364894 242711288549935658 304768948795017902) (.w4 4724857160012262 91595617469661186 61718579272293745 119707325060681598)) (.seq (.w4 22595541637336550 139263320417965578 163753056456876710 62841210638113522) (.seq (.w4 92114586709723642 161224093721495302 195283307930035946 106897937180462166) (.w4 1764778606267874 139119924230953498 339961696137710846 162063468019786946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62983172167637746 63404177771529978 155587219728566842 90011775142531402) (.w4 161224093720970998 71947162550406 213712670045054086 26953086672381734)) (.seq (.w4 329084185928345246 106892796126500270 1764778555809838 308292643202335358) (.w4 91554488732814582 242706744647555002 304768948795017154 4724857160012262))) (.seq (.seq (.w4 26961268506166718 350517475868477122 235530206281240903 309837547307475594) (.w4 310964469278249470 70512935377650 117132742486205574 131418575528993418)) (.seq (.w4 259452718834984497 161218291270618366 114676565563347454 103522715730781445) (.w4 62841210644537990 304768957385214522 337323272141476326 162062716381761169)))) (.seq (.seq (.seq (.w4 328973881182463214 116751240737885371 131388738375587078 352622525281667626) (.w4 51721849513511274 328979911312212102 90006569782027502 161224093720970998)) (.seq (.w4 354169739120453354 221740887362044714 113085774098796350 137438354402255518) (.w4 163753060741484734 63404177755802410 165864187500896726 329396093693527506))) (.seq (.seq (.w4 150668971137502346 23581703770056426 234400711394658366 118720659408617530) (.w4 72130129654254974 310964078571751414 62559727043681010 10349262868259286)) (.seq (.w4 108729762125514174 71047943964003298 230746819626999329 277045935780990666) (.seq (.w4 91418552987755822 272259671572419482 62559727271479422 62841210641647718) (.w4 96336711360383674 161224093721757454 72020313576038 228911498448675986)))))) (.seq (.seq (.seq (.seq (.w4 350510161611133114 198801535747001019 83534689521045194 337850384751201326) (.w4 111964486804900950 61014960493892074 137157716887019706 310964430598900410)) (.seq (.w4 62983150698175218 165723312707274490 329396093691298858 71005419492804398) (.w4 350511660544104810 295346563696204143 111819351383287422 98315437180393546))) (.seq (.seq (.w4 60593267743197310 109993337314024202 150945558419146722 62426565967024642) (.w4 62841210641647338 56648417613652438 150666467355459586 71047943968592382)) (.seq (.w4 62983077698412953 350511634917820154 254524798028126575 212727280017280382) (.seq (.w4 355294754841246 253962303161439898 150945558458866798 89586818160464386) (.w4 161224093721233150 309421420520211902 121492890205889158 220753895265601430))))) (.seq (.seq (.seq (.w4 359611201291086 204704105014697814 98591418955406358 9228336689908842) (.w4 150662773415021654 162345642908258494 67908146740271858 161224093721233150)) (.seq (.w4 310968923107955302 2049701239564010 257201863923802311 107034250979251910) (.w4 353324048123467991 353467006074163666 208087203689997450 137437147565982862))) (.seq (.seq (.w4 102393929600667838 220467193270175682 304768931614624250 15411070809346534) (.w4 228911498654187522 76211516906344634 229096143576048218 109846647079374537)) (.seq (.w4 134475200580623714 337565112954331490 99996294247418602 161224093721233150) (.seq (.w4 150666467108916242 310968923077677566 133174101739379054 109846646965733410) (.w4 6359 0 0 0))))))))
def a20 : List (Nat × Nat) := [(972,623989789441138250873496477760),(1464,596755108576859903517547634752),(2363,112713365028937),(686,42041723982071244729291617953370415169),(504,4543764891206750676432863332212781),(2097,26310196395581080598809969799748086397907694125067),(1627,37222521988765700950961139616221495341),(291,40047537137911797421831553061011062829),(1589,321785942809588045546034557636333161701828721061093422)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17382018470583649 328698651201310446 235246102767010426 48489848151021210) (.w4 229051514408994482 242711288687167606 304768948795017318 329396093691302374)) (.seq (.w4 150666467108916242 335982560535712254 304489660212644170 137437564200226174) (.w4 256075251079520902 71947201483554 126137227321615506 83533143332821094))) (.seq (.seq (.w4 337846433521013366 107740292140044014 111113160043201678 265363951178940430) (.w4 294776531389058162 96620471477273218 242711288550068034 62841210638763854)) (.seq (.w4 51721540369326550 64672142528675842 71007008670423402 350517330070411630) (.w4 153477583545993187 252983231020730454 111819351293631598 98315437180393546)))) (.seq (.seq (.seq (.w4 31460607653644414 71005505518372538 150810833997728822 310964434916937922) (.w4 99996294079383278 161224093721233150 329396093695886782 332640039552355346)) (.seq (.w4 350510161611133114 136307219069704559 313354352229426554 62841210641648758) (.w4 97084379294147030 91270475352187505 113092086385977066 49333740455660590))) (.seq (.seq (.w4 150804816773717134 51721342940287490 242701861252562946 95637201993705194) (.w4 90708436124112398 161224093721233150 134164074521234162 198654312818351906)) (.seq (.w4 328702447939034134 8377898702802006 121248960548641286 108018214960826342) (.seq (.w4 162345642908258494 70684578618098 97040665158689938 350511312661586566) (.w4 153616740240756383 199642516046155494 18085323702082630 242561535964548206)))))) (.seq (.seq (.seq (.seq (.w4 2044015855606302 306318843580715982 162345295027966150 242706796015587850) (.w4 62841210638763854 107034177906614742 49336304465940254 24700857283314510)) (.seq (.w4 211593755033614 150947169173439790 65559181957861146 234543081147272485) (.w4 320110739538648074 74104380134464030 96900069338845734 161224093721233150))) (.seq (.seq (.w4 136028995270020114 215793157797122234 134194245425893546 65516588666788590) (.w4 124063495607222534 331789915307182762 111112258100077706 49336424859108658)) (.seq (.w4 104781931455778590 136026800726281358 242706405161633762 92114603890117294) (.w4 165727693348865798 52426292852883934 107040912265250306 310962441986049838)))) (.seq (.seq (.seq (.w4 131705801494696122 47924566089338705 256074787168914954 94367331535102346) (.w4 96203563173350486 161224093721233150 91278313569453502 350511660544104810)) (.seq (.w4 29769326926537099 68335818061054930 282253149631348746 252981882464568626) (.w4 157560422301506670 328702447939029746 76218698041074058 136308460296931342))) (.seq (.seq (.w4 150810833874783902 310964434916937922 75648493848828658 62841210611763886) (.w4 108724767228633558 150669632652773166 97084379422462462 71850187921628517)) (.seq (.w4 109851619640970238 113092164940402370 59603587137999874 46796651545034770) (.seq (.w4 256079580498035938 179091866563710406 112247709961627002 62278243641270918) (.w4 62983077702862950 10349125562992378 64672194068283394 150666467133688970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162345299397120510 264843465469137410 72553875430641433 74278807342614522) (.w4 293932540395853729 264630633694300218 134193725603906514 180218139951571106)) (.seq (.w4 331790623927243746 108861128301290634 203583956047301746 60307493552987266) (.w4 242711288539320090 106470845621405518 62420170668050174 63404177775462122))) (.seq (.seq (.w4 304768957385214522 107035921667527142 112803882308273966 329396093691299902) (.w4 211884396055209706 93242037235815286 333065456147958394 225957449950897242)) (.seq (.w4 96196807327161454 96336711360383562 43000364370560782 112811149287818826) (.w4 62982034007197506 64673796068148986 150666467133688802 65418444429529598)))) (.seq (.seq (.seq (.w4 111401502398549745 248900495302003854 179093953727241238 331792041241022842) (.w4 65375954523858058 162345642908258494 62982961719616134 63122694200952570)) (.seq (.w4 108724767228633558 228912310201419566 350509040624668858 25122528707643203) (.w4 233561298900817814 68331364265956394 97604675997731518 334049042196006038))) (.seq (.seq (.w4 157420346239158954 351863196422526 328702448143898298 111115668041565498) (.w4 189510864427883542 107736542404478306 213993676868493826 243554304649011362)) (.seq (.w4 150810833874783366 310964434916937922 96196381899687758 102108030719822530) (.seq (.w4 63264312130340606 62419818627532546 165723312707274474 56648417481392574) (.w4 64672194068283394 228916514954218634 350511660544107758 100003539848825543)))))) (.seq (.seq (.seq (.seq (.w4 161224093721233150 172445740800740470 119004217379195830 300692801651805650) (.w4 272259671572419554 62278243519760510 62983077702862670 37511460815570682)) (.seq (.w4 91270235042676738 350511660544104810 252984193166381863 328701919658051910) (.w4 257201958403378082 234403739642433194 118856599253876974 71848693337361794))) (.seq (.seq (.w4 162204561822387198 10351612354826758 137721684726711338 174135539848777914) (.w4 212024880960963362 94364977995520770 327435930699239758 256079610435142802)) (.seq (.w4 62841210638108494 96336711360383562 161224093721757454 329396093658796650) (.w4 228912310156463122 243310629761257658 126312567987573589 124211504430520202)))) (.seq (.seq (.seq (.w4 329118029037248094 228635473787692158 310258990770097990 310964087001783654) (.w4 62841210638108494 16823187332604374 329396093693527082 228912310156463122)) (.seq (.w4 350511978382299322 232571248684997379 33710285741034762 150665543732892866) (.w4 329396093678059746 62841210638111714 71849784342946262 121779175545964550))) (.seq (.seq (.w4 161361592861663422 162204553192605690 328693093431057138 256075251245716450) (.w4 71947201483554 62982961803502738 350511634917820154 273101944532013547)) (.seq (.w4 134758230409021786 150668481671925102 68616932533932546 161224093721233150) (.seq (.w4 84277267825623682 242711288574321101 22596465042326354 123749182555358918) (.w4 104785152754518362 62982098450976954 112102329643894522 84275567066030302))))))))
def a21 : List (Nat × Nat) := [(1627,67707225384273220125843529),(504,626465669593626628942376026208),(689,60452748115856116102537280),(1660,626470506440697803871740100681),(1225,328069590387272917594128195679723312390189),(1881,2676395712351816022755767278901966374796009517),(1728,306288029599652376044127154187254643564589),(1146,21925033675586077142408599521422349441847041466413),(1337,38387564065723645541326864),(598,2670245585483434226976937788364841849280971131128252881693695460392021648575994975344781055623179)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 242706748639611225 68295438162531558 109291990600845594 121811734347589346) (.w4 294917668316056702 124486425275335614 111398813892282714 179093378280000170)) (.seq (.w4 329124742051074426 111113864167367806 265363951178940430 294776531389058162) (.w4 172481216106136194 242711288550199810 106470845621405598 73396517938858690))) (.seq (.seq (.w4 63264312130864910 165723312707274498 71947179594346 64672142323164306) (.w4 150666467133688970 106513791031382526 346710459729910229 150664427039819770)) (.seq (.w4 350514529471240946 33712639382824575 111402653710486578 353662962436778) (.w4 300693364306674994 157278947324791914 62426566069396858 99996921157060330)))) (.seq (.seq (.seq (.w4 161224093721233150 112943808043876646 162345299397118498 189364139705963010) (.w4 329396093691300818 350511660544104810 121676601852470911 242706396498167782)) (.seq (.w4 94371655589013226 111821619197709402 112951135215355646 350508563837422646) (.w4 124201862401657947 256075251245716450 189372871506594906 229053047674964946))) (.seq (.seq (.w4 62982961938769566 165723312707274490 329396093695886782 162063815913445738) (.w4 288131814494899218 99997410798019266 161224093721233150 281689790842119914)) (.seq (.w4 172336505810389602 225113003739520142 242706748759024890 62841210639551326) (.seq (.w4 92114621070510770 161224093721495302 329396093691298086 150668971142352706) (.w4 111966929652000490 157421093443669134 159107143091428722 62983150780224038)))))) (.seq (.seq (.seq (.seq (.w4 63404177771529978 220467201860373050 304768931614624250 329396093691302374) (.w4 350511660544104810 17521879852033363 172336505593045187 94793048754948538)) (.seq (.w4 336161655186459734 330812260452467330 62983172426501954 63404177771529978) (.w4 220467201860373050 304768931614624250 51726088743883238 135885363176079362))) (.seq (.seq (.w4 98730614694814342 332640039705453226 288205888546607290 316592276647906605) (.w4 107876296551766634 350510861663929094 223847869550068487 61295202735953690)) (.seq (.w4 247209588341809998 91413807182717798 189366476281292154 312230264799174654) (.w4 310964477867927198 90707619847931630 62841210644531994 66359660701485866)))) (.seq (.seq (.seq (.w4 161224093720970998 51722171733840486 64678928270296578 162063815913445738) (.w4 350509981284901550 135040933890662399 196969427370314802 119134685678079702)) (.seq (.w4 136448798372463486 179091866563710810 98315437307927026 62278243486473786) (.w4 99996921157060430 161224093721233150 108729762125512930 91271527811974958))) (.seq (.seq (.w4 350511660544104810 334467496801634431 304768931614624638 244217887017208446) (.w4 118430658757853422 108018214960827766 136173289004112671 300125517964056458)) (.seq (.w4 17529271305446510 155870159377210478 163471199382086906 96196081414120070) (.seq (.w4 62419904380077822 63404177771529962 51726088739693014 91270235042676738) (.w4 48489010533570922 113093164662236906 62421931650260878 51725947139458794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150666467355459586 124035506550149630 333065280057056078 103516582406334090) (.w4 136449146134403314 62841210613598738 107040392724292054 162063815816841762)) (.seq (.w4 137686463100029054 310228115364711294 295059595456743418 310964078433735458) (.w4 71947162557170 300168574990886034 135044756331892181 102247978185592202))) (.seq (.seq (.w4 113085988686602866 111118459774772362 300130508846341490 163471547110067070) (.w4 102393929739211310 220467193270176430 304768931614624250 71947154297446)) (.seq (.w4 91275766674826386 161219390824454506 71849414031419114 172342058995355014) (.w4 150662872308063342 62982961875198598 350511634917820154 265223248001405319)))) (.seq (.seq (.seq (.w4 328702447939031826 312088264707740038 90708247084212562 161224093721233150) (.w4 71947162554982 228912310197494930 328131788566106298 28221720354203370)) (.seq (.w4 113086770454267386 102814381082747998 55243572396630842 47641183895749954) (.w4 17523288364875790 111117089870650418 163612284608783610 103092518991237678))) (.seq (.seq (.w4 63546044805089022 165723312707274506 64672193811911274 51726805977467638) (.w4 110131682707308546 2047897417656042 256075650438073730 159107143102436246)) (.seq (.w4 137855254123842618 76500838916887814 347839692797839906 62278243641270918) (.seq (.w4 304768948795017746 71947154297318 150669632652780690 208052183620719102) (.w4 198238379667167394 298717885431352702 76353298211215106 62983077708630118)))))) (.seq (.seq (.seq (.seq (.w4 62278243498919674 70512775733718 228919079072638098 150668971142615550) (.w4 254531574379423466 280282812003058598 93530478517754930 162204561822387286)) (.seq (.w4 92960235873440262 62419818480731902 121531741363701482 93565942289862842) (.w4 169527957765161485 93530092214750314 121533171404574882 233132334712296506))) (.seq (.seq (.w4 198232899303971354 165720486475533430 71856968237190 203863197750731922) (.w4 304768948795016994 229053799205507558 137433604316276382 350511312821232262)) (.seq (.w4 224266006135608835 113085773919491366 310963674697240766 217795288785719482) (.seq (.w4 109707434225897198 104929313164171138 13725528131571402 102388616783138174) (.w4 62419114106095358 52429634581235434 137440209750001154 350510011276665478))))) (.seq (.seq (.seq (.w4 121533381882583247 223424909719569958 331789537330008442 111112258100077706) (.w4 149819632880387378 4155172597603526 235524880593656350 137436206968150778)) (.seq (.w4 82829000652821042 220467201860373050 165720293119560186 329396093691297926) (.w4 64252884845271402 161224093721233150 150668971122556978 242712413893764334))) (.seq (.seq (.w4 314622277026686698 85081620870010650 30752118435941758 48209412440136462) (.w4 105631299831529970 210338500789865614 89584017995539706 62841210639551258)) (.seq (.w4 304768965975411378 19211146203828710 112808503589537354 198092200593918074) (.seq (.w4 310969532892120510 281516581311549626 315469859867528190 67907932154039290) (.w4 161224093721233150 193039582 0 0))))))))
def a22 : List (Nat × Nat) := [(2079,326708460919492595349602698678385429192749),(790,34713340282321462337704494474030997345629020626989),(2388,2843689418449585185215150313033563539578929197),(2096,90673605917178743738310667),(735,631425892895606261198790131850),(1735,3163239179972102090341815565526133918383482196795752439819),(2466,39050636468050974504895894575358246985),(1747,326708461000736142082172757864502235365452),(1627,900816144285442121),(745,62481261494632492013601367371478016055),(588,67707225384273218917859401),(1494,21376959411214389282797880111001615314665416794129),(1472,203555027497552228602212465745871407366293767388913676)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 350511312801044225 196969534626764547 33991430014049294 30751427067446074) (.w4 221883493138239214 207242301772728714 212014641119686 46937376148488206)) (.seq (.w4 252980443681195314 111820987833982062 309413698364838314 62278243498920038) (.w4 203861569760592006 304768948795016994 243553630271640038 150805168873738434))) (.seq (.seq (.w4 347835230242934586 228919577180964286 310966470688313854 210378057644970170) (.w4 134484713966867825 233416421086137430 31458537545474094 235109088931813470)) (.seq (.w4 68612053357368222 304768948795016994 19210811196248550 162066203912241154) (.w4 150668971122556978 242712413893764334 315469429261051626 84093786879101582)))) (.seq (.seq (.seq (.w4 103099721521891726 70512684107518 330806479406703762 63264312361422658) (.w4 165727921077815042 96339756574382442 161224093721757454 185009424196019946)) (.seq (.w4 87611987957326154 208083673031314398 235108672312513594 137440252989869846) (.w4 62841210644531138 63404177775463090 304768957385214522 4719767633203686))) (.seq (.seq (.w4 115897375654477826 312229131061895814 350511660544104810 350790674481718459) (.w4 137152305227828222 235533788363692202 62982759937937970 1764138773317370)) (.seq (.w4 242706396720860382 88885199994726122 99996315680187850 161224093721233150) (.seq (.w4 98730666097971814 350509616059713934 111820777384089071 193869341462694762) (.w4 91836629274269942 64812514822000442 163469219423917850 62983172188211730)))))) (.seq (.seq (.seq (.seq (.w4 4719626028779258 108729762125514174 312229131125460190 330808412174358890) (.w4 32448066763859690 95077323937091274 108019645217183070 31458537545472490)) (.seq (.w4 22454327407612986 135887437557471714 82833540590144054 310970095640707122) (.w4 62841210613603058 19210811192058326 332640039798898690 350513704959152314))) (.seq (.seq (.w4 216527948209490227 163892333632356402 4722112683249850 350509496047042562) (.w4 116329041149204979 200067576124868606 62419857168472562 62983077702862570)) (.seq (.w4 4719626028779258 150666467355459586 135994731316711934 333592539865750054) (.w4 72412828924449402 234406114539150386 113512551814988754 83952478154329278)))) (.seq (.seq (.seq (.w4 105351525636180286 150804816685370602 310964434916937922 329396093652769522) (.w4 84100163796838122 315467282887281586 233704106402322982 4722112683250226)) (.seq (.w4 150666467355459586 284187677307507198 124069061827299970 124455798923267874) (.w4 284225463311468522 96195973872028190 304768948795018010 162063815816843750))) (.seq (.seq (.w4 109847732713662186 67909538508249598 304768948795017154 281872701544664518) (.w4 109713558798669953 281830108386886850 203582869442075714 157420646824350326)) (.seq (.w4 333619124571146994 361874923529430 259175899542916182 150101103427913042) (.seq (.w4 94649257310231070 1766633886648114 115620006486412742 150945558458864178) (.w4 310964469276807682 96900696406694642 63264312130340606 165723312707274498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71947184701574 257168342991053970 94654969923570774 113789779166693354) (.w4 256075251249881287 235252180085969530 161222208193235966 71947149058694)) (.seq (.w4 278278279049585810 333623522725663142 124203008962665274 83248790880064122) (.w4 162204557485089438 62278243641270918 62841210613598894 15411070805156310))) (.seq (.seq (.w4 150666467355459586 350510217559478782 119003478578209439 346425746416536022) (.w4 62419114107145606 92122811622295274 350516015559411462 254525528160108935)) (.seq (.w4 42858682032526086 13725193103282898 157560422240032410 329124797766632622) (.w4 256073288242626570 150101103368281286 94646087839587130 22729158122866482)))) (.seq (.seq (.seq (.w4 137715182262098682 114780095616197278 162204561822388786 242711288551248390) (.w4 62841210613598110 4719763334046166 329396093691299014 350511660544104810)) (.seq (.w4 95495194327157951 275217211814516602 121248668475921226 216527406917556394) (.w4 115625353595659014 242711288551248434 62983077676517278 62278243498919674))) (.seq (.seq (.w4 70512775733718 162063815816848530 116148915802541050 254954148566868686) (.w4 248897600537297158 187682892035857430 159810817649740906 76353384020255450)) (.seq (.w4 98311241010844718 150804829524658718 242706753064603842 96196381893789422) (.seq (.w4 62841210639551258 63404177750166194 228914586579050966 108724655549654254) (.w4 350510161537341806 157560422396892207 113508175302304906 116039899817909378)))))) (.seq (.seq (.seq (.seq (.w4 62982098424631482 112806017085671162 34418189851797226 212165871860515074) (.w4 68616932384640086 161224093721233150 157423471931401962 108022497282429310)) (.seq (.w4 235533814138736002 173745976524996658 242706787425913850 4719763247138718) (.w4 228919577180964426 82827514593874106 62841210608359074 332640043937243606))) (.seq (.seq (.w4 267864173062727326 108861424637250666 108018172104871286 99998974221292082) (.w4 96336728540777178 161224093721757454 172941885658693682 204289099568451265)) (.seq (.w4 76078776613409186 172901388442341802 207520877684395806 136031138439170794) (.seq (.w4 124066141212052098 62278243704835286 62700576204458514 51721171006326514) (.w4 228919577180964354 82827514593874106 62841210608359074 332640043937243606))))) (.seq (.seq (.seq (.w4 66403606916966046 182326393482452077 313918440369228906 76353383886555134) (.w4 347835483647839170 62424482908934706 97745237326628586 63545915956070142)) (.seq (.w4 4719626028779274 228919577180963110 229055208093459694 115020043778328882) (.w4 30752028362867382 115337685342683982 75085737213886474 22308320172116978))) (.seq (.seq (.w4 113512268443487254 85926449530215446 295762007240018562 113788099773928714) (.w4 69878471653657826 161224093721233150 329396093695886782 150948388807052306)) (.seq (.w4 350511316957467142 75507898157271127 191195200119574022 17523288546286714) (.seq (.w4 253965653323096558 111122295333788782 74382071366750394 108729762125513250) (.w4 306682634 0 0 0))))))))
def a23 : List (Nat × Nat) := [(2214,4543764891207414822269361836752969),(588,1008916279439229001),(1660,328069590387272917594091288652738860523551),(2213,3033228051971617319883951039246955647229583368),(596,306288528141324999341368993575487972565008),(2019,4888617849160327279468673306722334),(1182,348491185430743125014493512437870199414801),(815,306288029599652375742375328146909750100013),(1234,306288029599694475073033765560979105882143),(1526,284371683592785585749490191874702163672017228347580432),(1291,60452748115846216873934879),(471,60453375318680264516378688),(542,596747552347765460913179140126),(533,21925033675586077507526634406020957298544961896464),(2339,2513906313112191770770810674294586660023719800357875120997321571464642561037100801001235813945358791716585484)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162204909714875533 107596431985545406 69879051400321850 161224093721233150) (.w4 280528283566932878 267897663945644206 75790588584074350 328702976426577002)) (.seq (.w4 151085406778493938 5709358149079226 242701852406251814 329396093691303422) (.w4 69879051400321850 161224093721233150 227646513541129962 33992134441373390))) (.seq (.seq (.w4 30759217969696582 169521755828716014 333622324386664830 205275657968886998) (.w4 64812501853345478 75089495319709674 114776968765835386 68616932533937822)) (.seq (.w4 62278243477424066 165720318890150458 329396093693527486 203863197677853034) (.w4 62981987001375086 82828932065986298 280422964262184682 108019434978876438)))) (.seq (.seq (.seq (.w4 345871854573784110 282111501893051074 150803644100714654 242706753064603842) (.w4 62841210641648478 89867614532082026 161224093720708846 293835388070202602)) (.seq (.w4 113508175313184077 294925717156072558 22591886652674754 116043803943438022) (.w4 162204875322892446 107876863377347110 70512851622426 162063815816848530))) (.seq (.seq (.w4 235953293881353962 310688169685879894 91130523848873134 60593267723542986) (.w4 33713803361324166 100001392437175966 96336728540777178 161224093721757454)) (.seq (.w4 51722339100983430 228919577180964426 108724655549654254 350508752788068718) (.seq (.w4 94649167305282243 112839062386183402 186129402339331921 124485939933288062) (.w4 182187975162930790 112801150808293786 242711288483875562 62841210613598894)))))) (.seq (.seq (.seq (.seq (.w4 54113708304179670 150666467355459586 328662901176209918 256081594709379130) (.w4 115337792694585762 116040037156724958 75653806802406562 304768948795017362)) (.seq (.w4 86810542661636582 286049793392313377 104782820440212338 93808255740872390) (.w4 119841555600446074 163753060741221842 304768948795017118 109987998599549414))) (.seq (.seq (.w4 108016462567773086 70512851621982 137540709089879186 202597801512081762) (.w4 137715345465608810 62982158579863738 350511634917820154 121814388695272043)) (.seq (.w4 134763122398107179 134900488311215742 199641300730972034 55385005678203510) (.seq (.w4 328702448143901962 111956687122531154 235250810185256050 93807048855062214) (.w4 106894694551063170 219480553493957630 1764611153003134 310970095706114466))))) (.seq (.seq (.seq (.w4 68611426154388210 92114818670070446 4719763242682118 329396093693527486) (.w4 203863197677853034 62981987001375086 82828932065986298 96943641878136682)) (.seq (.w4 115344535809887385 32865616102234442 36663251990154238 114068406500660054) (.w4 116185773918853534 64812501946403766 75653806802668706 304768948795017154))) (.seq (.seq (.w4 37507126925398502 108729762125514242 91128483691695158 162063815816841962) (.w4 281549001637340906 157560422299011714 111122278259167658 22454327664118782)) (.seq (.w4 98305189467855330 62424483046296094 62982098424628970 165723312707274490) (.seq (.w4 228919577180962950 98351016755269818 134625451455224097 289852153916623958) (.w4 22454327507491306 124200887325235682 31460607617468834 347834740589529794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165720293119564530 71947162550406 162063815816848530 64256814802736802) (.w4 161224093721233150 284186212723657010 213297869736221170 312374043160809290)) (.seq (.w4 242706787425915722 304768948795018098 329396093647524326 233699545209182570) (.w4 312370382911284970 213297869675925690 103094013529361874 350516015559149310))) (.seq (.seq (.w4 71290953239664559 332177833505655806 136449154728266170 332248914154820198) (.w4 333623071754888097 245239293362640762 94648136629297734 233703273257834414)) (.seq (.w4 103092342766903942 63545915956070142 63122694200952586 70512775733718) (.w4 162063815816848530 22598624554362602 116326503021612258 228914444978818286)))) (.seq (.seq (.seq (.w4 284265238872658106 304773999940013913 336161697051420394 161218596220505546) (.w4 350511660544104810 292102703949716283 178921447478463874 341366592824607574)) (.seq (.w4 334472805230120022 62982862960267450 62278243498919674 70955157365206) (.w4 203544430759978130 111822387933678734 150668395575579050 62841210613604998))) (.seq (.seq (.w4 71947294810582 292146538170885266 305616354521982185 87614960148226922) (.w4 312089097832958710 213295147671167086 14431152492186590 235109088931813470)) (.seq (.w4 109995020837786526 75653806986041842 103092566079113154 63404177775463090) (.seq (.w4 70512780055142 162063815816848530 332640043976952850 304768948795016994) (.w4 350508752788066790 86063458926889027 137856082953965062 108861123800798774)))))) (.seq (.seq (.seq (.seq (.w4 314625263232426738 163894107546264326 89581311919329830 304768948795017902) (.w4 329396093647524326 1764164399602026 173786310588830402 228916493465489189)) (.seq (.w4 173742699415802042 64252884771473258 161224093721233150 350517330070411630) (.w4 71290953228650619 18473971961629694 214699614888985450 22730584296325238))) (.seq (.seq (.w4 124203846481152922 62983172218621382 350506768719873786 136032203634544071) (.w4 340093079186743879 149959206380700174 113082698842055946 177541035242625270)) (.seq (.w4 124062073905816134 1764520812677098 163471594538078914 4716838537208454) (.seq (.w4 329396093691298338 108724655549651306 64256814802736802 161224093721233150) (.w4 350508984701356338 116467240306510867 176417330134945007 62278243500104026))))) (.seq (.seq (.seq (.w4 318986416077181771 118855693068214602 98591912858422730 106893513588674986) (.w4 14431152661531646 235109088931813470 109992126136647730 82826049928367122)) (.seq (.w4 242711288722954606 103092566074919014 100559875393521406 161224093721757454) (.w4 51721171006460518 332640039798898690 103136091359350970 313079659005678261))) (.seq (.seq (.w4 304768948795018158 150666467203027430 105247153605382654 32018034368127217) (.w4 279578729432678458 107878581278541826 151091140756046314 150668971135796194)) (.seq (.w4 80715201275209450 223565350791483046 258327849788441126 113085795370867822) (.seq (.w4 313924449065307222 100003978030556410 73959467892280026 63545915955545838) (.w4 223601604793403146 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2087,328069590387272917594091302191575893008400),(801,4315522267666484291896847883906666251973541904),(666,154689481802937435927136629128910287111345998105692728740836245528),(1200,7526920169693970432016),(2360,46590739803839097074894236332411548311899016364096),(1515,4888617850067169150585940592263244),(827,7849849652200312960418047232409616),(1234,4315522266004949297165703042848966121515221022),(732,109962908237897),(747,5152358509832710494291220134494281),(509,3167010745091338475381992995482859796812898335),(1588,3170851248377149687312636443942489464387148915496099989701225782654527816424185390910012123332622)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17242071202339025 115899668945378034 162204909714873098 310963451508105902) (.w4 329396093647524026 101227787099377854 137293042793908498 215830956574310762)) (.seq (.w4 233977738792339102 157275485422945586 165585469978649334 71708097664846954) (.w4 137151893018319626 312370302148485338 309420862462692574 150804829744074354))) (.seq (.seq (.w4 242706753064603842 63404177775463234 62278243498924154 165864187500896726) (.w4 71947154292870 150669632652780690 103099665691251198 313882853558788742)) (.seq (.w4 121248758852815894 345865674087539446 100001392287878058 96336728540777178) (.w4 313354798873511694 34982755736691158 48212198960506602 150945554124184350)))) (.seq (.seq (.seq (.w4 244295792254845418 105486361943805725 292951251898403982 16117764691139354) (.w4 258323675065422966 256079610377471122 327436012613340246 62422034776527038)) (.seq (.w4 62983077674551018 63404177771529978 165861039198112254 112248199334397442) (.w4 151091140629695006 228919087675540450 150664401453257214 90047505080984166))) (.seq (.seq (.w4 233976085183665449 111394003397185310 176422256582003638 90006479367903098) (.w4 304067503494339358 129830859429577698 150804829744079562 242706753064603842)) (.seq (.w4 161224093720708846 309836873013460994 228912306090871666 100561881225045230) (.seq (.w4 83953439337719530 108026576199323834 311100271903444606 242706396581398866) (.w4 309843632985276550 19466238442152582 313918358754630830 212588831725659386)))))) (.seq (.seq (.seq (.seq (.w4 17249789136675578 99997513898724290 96336728540777178 112247447774103310) (.w4 186375148670355998 108863743728883054 1765826618527338 304070776140276362)) (.seq (.w4 347836127791489738 150945558471184582 242706787424473602 62982961707157230) (.w4 4719626028779258 332640039798898690 103099665741713594 313397898904937094))) (.seq (.seq (.w4 121249308575076121 242706396498167822 72596056524923494 150663443667291929) (.w4 130543050746531191 190069690224971962 109430271402124002 244118478921729814)) (.seq (.w4 16117764691528710 497720309252646 253962320341441710 159388596526980206) (.w4 327436012613341518 310964439212036286 63967106219051694 62278243501541430)))) (.seq (.seq (.seq (.w4 63404177750166194 7956729861186006 309554891230609410 150663456309186758) (.w4 353661634193130 9219733781816062 256079580364737630 159107143230624662)) (.seq (.w4 17249789136668710 162345299311005302 304768931614628594 228911691705945082) (.w4 161224282792202426 211607426258020074 129130594866501218 117871625961544226))) (.seq (.seq (.w4 180216173021039550 329124741904667006 111113589277396462 252981916809757306) (.w4 189512054204865666 243547291142391474 72553875427631322 150945558418229794)) (.seq (.w4 89586818160464386 62982098450319262 63122694200952570 51726084444725718) (.seq (.w4 329396093695886850 107880230619519338 350510161749811814 311107405758498699) (.w4 242706787413594674 214838337068050154 67912059681708582 163471594538083018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62841210608360178 4719763334046166 228919577180964426 107880230619522286) (.w4 100566425256141414 311109749675501290 136484777216773926 136314288413419145)) (.seq (.w4 91276179067046998 312372011633807130 136451963632949798 347842157934348066) (.w4 4719626028786310 332640039798898690 350509860963422394 83674112925540967))) (.seq (.seq (.w4 150663675611522434 62841210643882630 304768931614624250 126141651137925606) (.w4 331799196711460710 256075250947794058 185986440116241802 12881584136326526)) (.seq (.w4 303649658884784502 63264312297851898 165723312707274498 33566537470509534) (.w4 70512915320030 350511312801047698 37366660230054263 118713027328940498)))) (.seq (.seq (.seq (.w4 108024966647844222 15692472843309250 21184348549349922 130121302117655142) (.w4 329396093647522674 332640039685924510 350516204630118586 178704713803014283)) (.seq (.w4 178669950344570541 493214941122722 253968646836389010 150803609737829486) (.w4 304768940204823042 112945190931730918 64529162986652138 311103754927281946))) (.seq (.seq (.w4 329396093647523442 70625731538657926 185988694711535141 217932011568825166) (.w4 256079580560819506 310964434906452154 329396093688545826 350514121436105846)) (.seq (.w4 178391885516145487 13862941388511022 150804829520462714 304768948795017038) (.seq (.w4 150668971122561510 185995221992318698 175996801193938302 41165730395658938) (.w4 94929590058294414 111817457374399574 62703501152551758 5704788447266546)))))) (.seq (.seq (.seq (.seq (.w4 112945190937755942 33566537591357930 13165305330469414 4718676846906590) (.w4 150668971321393154 304631654796338922 293087728642229946 311100864433291638)) (.seq (.w4 242711288722951794 19211146063708294 72097517339690 150669632652780690) (.w4 309836937227211262 233843056044648170 83537730355661930 234406136028793942))) (.seq (.seq (.w4 120404518437592902 114492139425171430 313221835317516382 150804816685371006) (.w4 310964434916937922 70684428671730 260690572656059538 111817457375186062)) (.seq (.w4 260755983757941870 105489888118378321 329118029038296086 111113589242406014) (.seq (.w4 12888035180092658 107884731887717374 162345299310612678 62841210638115462) (.w4 54118621746766294 17243123621625858 313212304704215794 28084526217144042))))) (.seq (.seq (.seq (.w4 31322971220542502 72270871488040202 150945554124179450 350507361243962098) (.w4 178391885516408839 9790603597256494 150664092032107386 62841210609799358)) (.seq (.w4 31359972297351638 133492726995947345 31317808676021522 20766126237880482) (.w4 257199282573606926 329680957587528754 64531026943218090 72279255268529074))) (.seq (.seq (.w4 62426565966893246 62982158579861226 5704788447266554 16818608756949218) (.w4 91129175159931426 4724200111145450 33566537672097794 309833982476493510)) (.seq (.w4 162063815816842098 7997549404169454 257201279696968141 111122557231238290) (.seq (.w4 333065060931405790 116322521373288038 303641373898247302 150810834076115594) (.w4 102393929739211266 313249404670510846 0 0))))))))
def a25 : List (Nat × Nat) := [(2201,109962706100288),(1269,703177750006226541773326598155),(98,8172624866257775668697448096955577184600699548524328467193463940923392012),(93,8892339559807241412681),(1852,168383990450169309078042177421322738754001117410312206),(2225,1873875510196132970719101533043654605405255169477133080293862902669377)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 304768965975417541 70684428669414 150669632652780690 13168410627740158) (.w4 107743589607646954 296473683364092182 161215821839141994 242711288539320830)) (.seq (.w4 329396093695886534 108868845009086186 291122390337395250 346151667405234410) (.seq (.w4 71148266016541782 62278243641270918 304768948795017902 56648151193424358) (.w4 94648742217056258 350511660544104810 176419198636164295 219488958675881046)))) (.seq (.seq (.w4 114490000681271934 33710380203181254 62278243641270918 4719763334046166) (.seq (.w4 91130949253267458 350511660544104810 173607150115521471 6403922954748486) (.w4 260436064387399686 309560994118835310 33575187593102370 33707154884330074))) (.seq (.w4 13168513640236730 310964434906588830 15692700254935794 56648438973268514) (.seq (.w4 332640039798898690 109989493364166842 13204836254556774 150663452149747513) (.w4 83678690115691142 188242672185582978 161218085222424766 51726805970649222))))) (.seq (.seq (.seq (.w4 162066203912241154 162200644946300014 296042812379958358 350511312632748786) (.w4 202452567189393923 182190960166244514 1764611153008734 162203707150240950)) (.seq (.w4 495972113785994 130535526082747502 189371325102621314 96196167313460854) (.seq (.w4 161224093721233150 51725212420608614 150666467355459586 252942546143351294) (.w4 43980746535541242 121670112284058538 309560633577246450 162345299311004666)))) (.seq (.seq (.w4 33566537591357930 137577872129330318 310967561791015842 4724199993182754) (.seq (.w4 180500031568941542 72020299417022 306282831619105938 64538199674657422) (.w4 94086801362326498 104783258624003790 310963683393217138 77196644903749454))) (.seq (.w4 161224093721233150 116040844537693698 180500426582598282 329396093691301690) (.seq (.w4 282815836559877866 329124742226841982 107884173362659590 7818144239783218) (.w4 292664743337462874 54114524254247646 33571399376374306 137150776488559194)))))) (.seq (.seq (.seq (.seq (.w4 310970095637954934 63122694200957682 4719763334046166 37507126925394366) (.w4 72097517340094 150669632652780690 309836937227211262 228350561712711402)) (.seq (.w4 237218088627048050 313080221651505530 62841210641648478 92114621070510770) (.seq (.w4 89867614439933702 161224093720708846 162063815816841958 235954573707945706) (.w4 242705086468129134 137262412388959102 113085739549399742 327435248019900550)))) (.seq (.seq (.w4 235805672495948891 111823654950733106 310716615184032858 42432621275185545) (.seq (.w4 107734609882980082 264624951677754098 134475664713387114 64531426321572674) (.w4 137431117593515802 115900317485435386 99998939861820074 62841210639550402))) (.seq (.w4 165861064968702642 37507053904920738 4724200111145450 52425361111711746) (.seq (.w4 162066203701478986 310964400689980654 350516170443395258 316310917740397023) (.w4 121952837056402854 105070089278916582 242706405149972398 62841210643614558))))) (.seq (.seq (.seq (.w4 91129011934134566 4724199993579866 304770456576655362 48811420843577830) (.seq (.w4 105491082138029909 48212779588979854 304773999702772842 20586271423660926) (.w4 267050812450471946 121951226344840214 162345299321232830 17241486950203838))) (.seq (.w4 116467240218204914 329396093647528586 150664401453255798 333865034284598634) (.seq (.w4 235951761607953550 111122810767084594 177401775484899754 31455354896978914) (.w4 91134492402976106 52434208457294302 242711288722951286 62982961707157230)))) (.seq (.seq (.w4 4719626028779258 71513370853814 150669632652780690 309836937227211262) (.seq (.w4 334428602713310794 189362980045923666 161218763729604226 329396093691306630) (.w4 350511660544104810 12879028750821099 217968205247486002 7251431947966265))) (.seq (.w4 118719529921479718 163892101643704182 137433514048295102 121527841390273118) (.seq (.w4 118686378149220538 225391270254681958 293231249469412166 121536311187278810) (.w4 235848042347698226 0 0 0)))))))
def a26 : List (Nat × Nat) := [(974,911196412728276935088135544897),(402,109962706542665),(372,7849889266281570227694831751757870),(638,77078356138413580725919817),(1903,742801805196608517229856940061),(266,132504574328905),(2490,4868283444865140352062298396147757),(1675,122094110839190813147399049212335235094334863632074145925752023036724546844810090721630065238436833601934721053462107292459942106369498575217998443921386754961852948486)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 51).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f6106420c641807fc0fd21f4c359c5920a8f150a29f45318a35146228b05148a0f12e023c445587db0efa194c318060d0a7c14f429e053b09581258206040b0814102416582c8058a0ac0152029f03e207b00c9016c025c037406d80b20034006400c0016 else (if page < 2 then 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7 else 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437)) else (if page < 5 then (if page < 4 then 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477 else 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7) else (if page < 6 then 0x2a6e54d8a9a95332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7 else 0x2af055dcabb15752ae855ccab915712ae055bcab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c9538))) else (if page < 10 then (if page < 8 then 0x2b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd1579 else (if page < 9 then 0x2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b9 else 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfa57f0afd95fa)) else (if page < 12 then (if page < 11 then 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c else 0x2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c) else (if page < 13 then 0x2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd else 0x2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d else (if page < 16 then 0x2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc317852f085e0cbc117812f005dfcbbf177d else 0x30026000bff97fe2ffa5ff0bfd97f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be017bf)) else (if page < 19 then (if page < 18 then 0x30846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c09981230226040c07980e301a6030c05980a30126020c039806300a6010c019802 else 0x31066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26184b30946124c241847308c6114c221843) else (if page < 20 then 0x3188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188c31166228c449888310e6218c429884 else 0x3208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c5))) else (if page < 24 then (if page < 22 then 0x3288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc831905 else (if page < 23 then 0x3308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca31945 else 0x338c6714ce219c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39985)) else (if page < 26 then (if page < 25 then 0x3410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f433e667c8cf899f033de67b8cf699ec33d667a8cf499e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7 else 0x34926920d239a46348a6910d219a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a09) else (if page < 27 then 0x35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a46940d279a4e349a6930d259a4a else 0x359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d5f9abe357a6af0d5d9aba35726ae0d5b1ab535686accd589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf else (if page < 30 then 0x36a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b39366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f else 0x37206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b51)) else (if page < 33 then (if page < 32 then 0x37a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b91 else 0x3820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd1) else (if page < 34 then 0x38a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3c387670e4e1c1c37386c70d4e1a1c33386470c4e181c2f385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1d3838706ce0d1c193830705ce0b1c153828704ce091c11 else 0x392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c863908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c55))) else (if page < 38 then (if page < 36 then 0x39ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96 else (if page < 37 then 0x3a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd7 else 0x3ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d17)) else (if page < 40 then (if page < 39 then 0x3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb11d613ac0757ceaf1d5d3ab8756cead1d59 else 0x3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a) else (if page < 41 then 0x3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda else 0x3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a else (if page < 44 then 0x3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a else 0x3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb)) else (if page < 47 then (if page < 46 then 0x3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c74f8e1f1b else 0x3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f127e20fc39f863f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d) else (if page < 48 then 0x3fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e94fd21fa33f447e84fd01f9f else 0x4040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe1))) else (if page < 52 then (if page < 50 then 0x40c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a4050809d01320254048808d0112021 else (if page < 51 then 0x41448285050209f413c827504e209b4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a062 else 0x41c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a3)) else (if page < 54 then (if page < 53 then 0x42448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e3 else 0x42c685890b0a16042be85790ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c84950922123) else (if page < 55 then 0x434e86990d2a1a4434686890d0a1a0433e86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d10b9a17042de85b90b6a16c42d685a90b4a16842ce85990b2a164 else 0x43ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e8 else (if page < 58 then 0x44d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a88949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228 else 0x45508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad1352269)) else (if page < 61 then (if page < 60 then 0x45d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a9 else 0x46508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e9) else (if page < 62 then 0x46d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad1952329 else 0x47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a))) else (if page < 66 then (if page < 64 then 0x47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab else (if page < 65 then 0x485690a9214a427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb else 0x48ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245648a8914d2292451489e9135225a44a4892911d222a44448869109220a440487e90f921e2439487090d921aa434486690c9218a430485e90b9216a42c)) else (if page < 68 then (if page < 67 then 0x496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c2477 else 0x49ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7) else (if page < 69 then 0x4a6e94d929aa5344a6694c9298a5304a5e94b9296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f7 else 0x4af295e12bba5764aea95d12b9a5724ae295bd2b7256d4ad895ad2b525694ad0959d2b325654ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca538)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052bfa57e4afa95f12bda57a else (if page < 72 then 0x4bf897ed2fca5f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb else 0x4c869909320a6404c7e98f931ea63c4c7698e931ba6354c6698c5318262f4c5c98b5316262a4c5298a1313a6264c4a989131126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd)) else (if page < 75 then (if page < 74 then 0x4d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a644 else 0x4d8a9b11361a6c24d829b0135fa6be4d7a9af135d26b94d709add35b26b54d689acd35926b14d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a39346a68c4d169a29344a6884d0e9a19342a684) else (if page < 76 then 0x4e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6eb4dd49ba537426e74dcc9b9537226e34dc49b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c6 else 0x4e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a708))) else (if page < 80 then (if page < 78 then 0x4f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a52749 else (if page < 79 then 0x4f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b94f709edd3db27b54f689ecd3d927b14f609ebd3d727ad4f589ead3d527a94f509e9d3d327a54f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c52789 else 0x5010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c9)) else (if page < 82 then (if page < 81 then 0x5090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d4052809 else 0x5110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d4252849) else (if page < 83 then 0x5190a31d46328c55188a30d46128c15180a2fd45f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd45928b15160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d4452889 else 0x5210a41d48329055208a40d48129015200a3fd47f28fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e951d0a39d47328e551c8a38d47128e151c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c9))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x5290a51d4a329455288a50d4a129415280a4fd49f293d5278a4ed49d29395270a4dd49b29355268a4cd49929315260a4bd497292d5258a4ad49529295250a49d49329255248a48d49129215240a47d48f291d5238a46d48d29195230a45d48b29155228a44d48929115220a43d487290d5218a42d4852909 else (if page < 86 then 0x5310a61d4c329855308a60d4c129815300a5fd4bf297d52f8a5ed4bd297952f0a5dd4bb297552e8a5cd4b9297152e0a5bd4b7296d52d8a5ad4b5296952d0a59d4b3296552c8a58d4b1296152c0a57d4af295d52b8a56d4ad295952b0a55d4ab295552a8a54d4a9295152a0a53d4a7294d5298a52d4a52949 else 0x5390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb29955328a64d4c929915320a63d4c7298d5318a62d4c52989)) else (if page < 89 then (if page < 88 then 0x5410a81d5032a055408a80d5012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d553a8a74d4e929d153a0a73d4e729cd5398a72d4e529c9 else 0x5492a921523aa46548aa911521aa425482a90151faa3e547aa8ed51d2a395470a8dd51b2a355468a8cd5192a315460a8bd5172a2d5458a8ad5152a295450a89d5132a255448a88d5112a215440a87d50f2a1d5438a86d50d2a195430a85d50b2a155428a84d5092a115420a83d5072a0d5418a82d5052a09) else (if page < 90 then 0x5512aa21543aa86550aaa11541aa825502aa0153faa7e54faa9f153daa7a54f2a9e153baa7654eaa9d1539aa7254e2a9c1537aa6e54daa9b1535aa6a54d2a9a1533aa6654caa991531aa6254c2a98152faa5e54baa97152daa5a54b2a96152baa5654aaa951529aa5254a2a941527aa4e549aa931525aa4a else 0x5596ab29564aac8558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae955caab7556caad555a2ab35564aac55582aaf555caab55562aab5554aaa55542aa7554caa955522aa35544aa855502a9f553caa7554e2a9b5534aa6554c2a97552caa5554a2a935524aa41547aa8e551aaa31545aa8a))) else (if page < 94 then (if page < 92 then 0x5618ac2d5852b095610ac1d5832b055608ac0d5812b015600abfd57f2afd55f8abe957caaf855eeabd957aaaf455e6abc9578aaf055deabb9576aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc else (if page < 93 then 0x5698ad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b395670acdd59b2b355668accd5992b315660acbd5972b2d5658acad5952b295650ac9d5932b255648ac8d5912b215640ac7d58f2b1d5638ac6d58d2b195630ac5d58b2b155628ac4d5892b115620ac3d5872b0d else 0x5718ae2d5c52b895710ae1d5c32b855708ae0d5c12b815700adfd5bf2b7d56f8aded5bd2b7956f0addd5bb2b7556e8adcd5b92b7156e0adbd5b72b6d56d8adad5b52b6956d0ad9d5b32b6556c8ad8d5b12b6156c0ad7d5af2b5d56b8ad6d5ad2b5956b0ad5d5ab2b5556a8ad4d5a92b5156a0ad3d5a72b4d)) else (if page < 96 then (if page < 95 then 0x5798af2d5e52bc95790af1d5e32bc55788af0d5e12bc15780aefd5df2bbd5778aeed5dd2bb95770aedd5db2bb55768aecd5d92bb15760aebd5d72bad5758aead5d52ba95750ae9d5d32ba55748ae8d5d12ba15740ae7d5cf2b9d5738ae6d5cd2b995730ae5d5cb2b955728ae4d5c92b915720ae3d5c72b8d else 0x5818b02d6052c095810b01d6032c055808b00d6012c015800affd5ff2bfd57f8afed5fd2bf957f0afdd5fb2bf557e8afcd5f92bf157e0afbd5f72bed57d8afad5f52be957d0af9d5f32be557c8af8d5f12be157c0af7d5ef2bdd57b8af6d5ed2bd957b0af5d5eb2bd557a8af4d5e92bd157a0af3d5e72bcd) else (if page < 97 then 0x5898b12d6252c495890b11d6232c455888b10d6212c415880b0fd61f2c3d5878b0ed61d2c395870b0dd61b2c355868b0cd6192c315860b0bd6172c2d5858b0ad6152c295850b09d6132c255848b08d6112c215840b07d60f2c1d5838b06d60d2c195830b05d60b2c155828b04d6092c115820b03d6072c0d else 0x5918b22d6452c895910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c7558e8b1cd6392c7158e0b1bd6372c6d58d8b1ad6352c6958d0b19d6332c6558c8b18d6312c6158c0b17d62f2c5d58b8b16d62d2c5958b0b15d62b2c5558a8b14d6292c5158a0b13d6272c4d)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x599ab331665acca5992b321663acc6598ab311661acc25982b30165facbe597ab2f165dacba5972b2e165bacb6596ab2d1659acb25962b2c1657acae595ab2b1655acaa5952b2a1653aca6594ab291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96592ab24d6492c915920b23d6472c8d else (if page < 100 then 0x5a20b43d6872d0d5a18b42d6852d095a10b41d6832d055a08b409680ad0059feb3f967eacfc59f6b3e967cacf859eeb3d967aacf359e4b3c56782cef59dcb3b56762ceb59d4b3a56742ce759cab391671ace259c2b38166facde59bab37166dacda59b2b36166bacd659aab351669acd259a2b341667acce else 0x5aa4b5456a7ad4e5a9ab52d6a52d495a90b51d6a32d455a88b50d6a12d415a80b4fd69f2d3d5a78b4ed69d2d395a70b4dd69b2d355a68b4cd6992d315a60b4bd6972d2d5a58b4ad6952d295a50b49d6932d255a48b48d6912d215a40b47d68f2d1d5a38b46d68d2d195a30b45d68b2d155a28b44d6892d11)) else (if page < 103 then (if page < 102 then 0x5b2cb6556ca2d935b24b6456c82d8f5b1cb6356c62d8b5b14b6256c42d875b0ab6116c1ad815b00b5f96bead7c5af6b5e96bcad785aeeb5d96baad745ae6b5c96b8ad705adeb5b96b6ad6c5ad6b5a96b4ad685aceb5996b2ad645ac6b5896b0ad605abeb5756ae2d5b5ab4b5656ac2d575aacb5556aa2d53 else 0x5bacb7556ea2dd35ba4b7456e82dcf5b9cb7356e62dcb5b94b7256e42dc75b8cb7156e22dc35b84b7056e02dbf5b7cb6f56de2dbb5b74b6e56dc2db75b6cb6d56da2db35b64b6c56d82daf5b5cb6b56d62dab5b54b6a56d42da75b4cb6956d22da35b44b6856d02d9f5b3cb6756ce2d9b5b34b6656cc2d97) else (if page < 104 then 0x5c2cb85570a2e135c24b8457082e0f5c1cb8357062e0b5c14b8257042e075c0cb8157022e035c04b8057002dff5bfcb7f56fe2dfb5bf4b7e56fc2df75becb7d56fa2df35be4b7c56f82def5bdcb7b56f62deb5bd4b7a56f42de75bccb7956f22de35bc4b7856f02ddf5bbcb7756ee2ddb5bb4b7656ec2dd7 else 0x5cacb95572a2e535ca4b9457282e4f5c9cb9357262e4b5c94b9257242e475c8cb9157222e435c84b9057202e3f5c7cb8f571e2e3b5c74b8e571c2e375c6cb8d571a2e335c64b8c57182e2f5c5cb8b57162e2b5c54b8a57142e275c4cb8957122e235c44b8857102e1f5c3cb87570e2e1b5c34b86570c2e17))) else (if page < 109 then (if page < 107 then (if page < 106 then 0x5d2cba5574a2e935d24ba457482e8f5d1cba357462e8b5d14ba257442e875d0cba157422e835d04ba057402e7f5cfcb9f573e2e7b5cf4b9e573c2e775cecb9d573a2e735ce4b9c57382e6f5cdcb9b57362e6b5cd4b9a57342e675cccb9957322e635cc4b9857302e5f5cbcb97572e2e5b5cb4b96572c2e57 else 0x5dacbb5576a2ed35da4bb457682ecf5d9cbb357662ecb5d94bb257642ec75d8cbb157622ec35d84bb057602ebf5d7cbaf575e2ebb5d74bae575c2eb75d6cbad575a2eb35d64bac57582eaf5d5cbab57562eab5d54baa57542ea75d4cba957522ea35d44ba857502e9f5d3cba7574e2e9b5d34ba6574c2e97) else (if page < 108 then 0x5e2cbc5578a2f135e24bc457882f0f5e1cbc357862f0b5e14bc257842f075e0cbc157822f035e04bc057802eff5dfcbbf577e2efb5df4bbe577c2ef75decbbd577a2ef35de4bbc57782eef5ddcbbb57762eeb5dd4bba57742ee75dccbb957722ee35dc4bb857702edf5dbcbb7576e2edb5db4bb6576c2ed7 else 0x5eacbd557aa2f535ea4bd457a82f4f5e9cbd357a62f4b5e94bd257a42f475e8cbd157a22f435e84bd057a02f3f5e7cbcf579e2f3b5e74bce579c2f375e6cbcd579a2f335e64bcc57982f2f5e5cbcb57962f2b5e54bca57942f275e4cbc957922f235e44bc857902f1f5e3cbc7578e2f1b5e34bc6578c2f17)) else (if page < 111 then (if page < 110 then 0x5f40be7d7ceaf9c5f36be697cc2f975f2cbe557ca2f935f24be457c82f8f5f1cbe357c62f8a5f12be217c32f855f08be0d7c12f815f00bdfd7bf2f7d5ef8bded7bd2f795ef0bddd7bb2f755ee8bdcd7b92f715ee0bdb97b6af6c5ed4bda57b42f665ec8bd897b0af5f5ebcbd757ae2f5b5eb4bd657ac2f57 else 0x6548dc89ba13182710adce1c82b8256a84c0f9aee30856156dc95b64b51f68ecd3098b735107124d6358c4376b6318db01cfeb7d86ea2d4adbaab7286f2acba17e3afc65f8abf057dfafbe5f7abeed7dd2fb85f6ebed97da2fb35f64bec57d82faf5f5abeb17d5afaa5f52bea17d3afa65f4abe917d1afa1) else (if page < 112 then 0x69fecda1b0c3965658ecd39c2a38d3662cdc01ce7b30c70bac895cb435e567f2cdcd8f2b5bd636cdff9a8ab772654ed6adb2f36d66e48e751bedb846689cc199ba530dd6438d4f9bbab8bc6440c245a8bb77d6384c715b9d34626e8ee25d8d7b5836144d14189eb97a71f8c52db83b5646480c585c033913 else 0xdae1cf3b1376f38caad8d0b1bf67f6d489c633309)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12333 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12333)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 11, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7179) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
  · by_cases he0_28 : i<1792
    · by_cases he0_14 : i<896
      · by_cases he0_7 : i<448
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := outPg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := outPg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_5 : i<320
            · by_cases he3_4 : i<256
              · have h := outPg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
            · by_cases he5_6 : i<384
              · have h := outPg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := outPg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
        · by_cases he7_10 : i<640
          · by_cases he7_8 : i<512
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases he8_9 : i<576
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
          · by_cases he10_12 : i<768
            · by_cases he10_11 : i<704
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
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
      · by_cases he14_21 : i<1344
        · by_cases he14_17 : i<1088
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
        · by_cases he21_24 : i<1536
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · by_cases he22_23 : i<1472
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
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
    · by_cases he28_42 : i<2688
      · by_cases he28_35 : i<2240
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
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
        · by_cases he35_38 : i<2432
          · by_cases he35_36 : i<2304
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
      · by_cases he42_49 : i<3136
        · by_cases he42_45 : i<2880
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
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases he49_52 : i<3328
          · by_cases he49_50 : i<3200
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · by_cases he50_51 : i<3264
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
          · by_cases he52_54 : i<3456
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
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases he57_58 : i<3712
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
        · by_cases he84_87 : i<5568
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
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
            · have h := outPg98 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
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
