import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4000f903c80ef03980dd036c0da03600d703500d203440d003380c803180c503100b202c40af02b80ad02ac0a702940a4028c0a2028409a0254094024c0920244090023408a022408601bc06e01b0060016805901580540130045010c03f00f803d00f003b006c01a00640180058014 else 0x67819a06641970658194064818e063418c062c183060818105c816e05b016b0598164058415f057815a0564157054014f0534149052014204fc13d04f013904dc13604d013304c813004bc12e04b412c04a412704981250490122045810d043010b0428109042010704141040408101) else (if page < 3 then 0x8b822c08ac229089c226089421b085c211083820d082c20a0824208081c205080c202080420007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007bc1ed07b01eb07a81e907a01e707941e207681cf072c1ca07241c8071c1c607081c106fc1be06e81b806b01a3 else 0xb5c2d60b4c2d10b402cf0b342cc0b2c2ca0b242c80b1c2c60b142c40af42b60ad42b40ac82b10ac02af0ab82ac0aac2aa0aa42a60a942a30a882a10a8029f0a7829d0a582950a5029309e027009bc26e09a826909a0264098c262097c25909482490920243090823e08e423808d0232)) else (if page < 6 then (if page < 5 then 0x10c843010bc42e10b042b103040b102840910203fb0fe03f60f683d90f603d70f583d40f383c10f003ba0ed83b50ebc3ad0eb03aa0ea43940e283890e203870e1836b0d0833e0cf43370c0c3020c043000bf82fd0bf02fb0be82f90be02f60bd42f10bc02ee0bb42ec0bac2ea0b842d9 else 0x13a04e713984e4138c4e213744db13504d012fc4be12f44bc12e04b612d44b412cc4b212b04ab12604961250493124048e122c489122048311f847d11f047b11e847911e047511cc4721198461116c45a1164458115c4561150453113c44c11284481110443110844010f843910d8434) else (if page < 7 then 0x16cc5b216c45ab16a85a916a059b164c591164058d1628585160458015fc57815dc57615b456c15ac56a1548550153c54d1528546150053e14f053a14e052a14a4521147851c14685181458514144c511144050f143850d143050b14285091420507141850514084ee13b04eb13a84e9 else 0x1af86bb1ae46b71ad86b41acc6b11aa86a41a686961a506911a406891a186841a0c67c19a866919a06661994663198065f197465a195865519506531948651193464c192c64818f063318c863118c062f18b862a18a4628189862417dc5f617d45f417c85f017b85ed17a05b616d45b4))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1dec7791ddc7761dd07691d8c7611d8075f1d747571d587351ca87291c9c7261c947241c8c7221c847201c7c71e1c7471c1c687191c607171c587151c507131c487111c2c70a1c247081c006ff1bf46f11bc06ef1bb86ed1ba06e41b5c6d21b406cd1b306cb1b286c81b1c6c51b0c6c1 else 0x1ff07fb1fe87f91fe07f71fd87f51fc87f11fc07ee1fb47eb1fa87e71f987e51f787dd1f647d61f507d31f407ce1f347cb1f287c91f207c71f187c51f107c31f007ba1ee47a81e5c7961e547941e4c7921e4078f1e3878d1e3078b1e287891e207871e187841e0c7821e047801df877d) else (if page < 11 then 0x23e08f623b48ec23ac8e4238c8d922f88bc22ec8ba22d88ab22a48a8223888d222c88a221c8862214884220c882220487521d087321c887121bc862218085f2140848211c846211483620d483420ac82a20a4828209c8262094824208c8222084820207c817205880d20288071ff87fd else 0x26c09ae26b09aa268099f267899d267099b266899826589952650993262097325c897025bc96e25b496b25a095c256495625549522544950253c94e253494024fc93e24f492f24b492c24ac92a247891c246c91a2464918245c9162450913244890d242c909240c90124008fe23ec8f9)) else (if page < 14 then (if page < 13 then 0x29f8a7629d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622980a5c296ca5a294ca4d2920a472914a3e28f0a3a28d0a3328c8a3128c0a2f28b8a2c28a4a2828389ef27b89ed27b09eb27a49e727889d927609d727589cc271c9c327049bf26e49b726d89b5 else 0x2e74b9b2e5cb952e44b8f2e34b8b2e24b852e04b7f2df4b7b2de4b752dccb6f2db4b6b2da4b672d8cb602d78b5c2d68b592d5cb532d44b4d2d2cb492d1cb432d04b3f2adcab52accab12abcaab2a94aa32a84a9f2a74a992a54a932a44a8f2a38a8c2a2ca8a2a24a872a18a852a10a7f) else (if page < 15 then 0x3204c7f31f4c7b31e4c7531ccc7131bcc6d31a4c5b315cc55314cc51313cc4b3124c45310cc4130fcc3d30e4c3730ccc2f30b4c2c30a8c263090c203078c1a305cc153044c0f302cc09301cc05300cc012ffcbfb2fe4bf52fccbef2f44bcf2f34bcb2f1cbc52f04bbf2ef0ba32e84b9f else 0x4931243490123a48dd2234875214484d20d482120348051fc47d91f147b91ec47a11df47751d1473d1c5470d1b846d51af4695197462517b45b115e453d14344ed1334499119443510643f90f343b90e543890d743350c342e90b342b50a942990a53274c9b325cc95324cc91323cc8d)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4dd13724da93644d893564d5534e4d213474d1533f4ced3364cd13304cb132a4ca13224c7d31e4c753164c513124c213074c193044bfd2fa4be52f84bd92ef4ba92e74b952dd4b5d2d64b512cb4b192c44ae52b44ac92a74a8d2a24a612964a352854a1127c49d1270498d2604961252 else 0x5195464518d45f517945d515d455514544c512d44a512543e50f143a50e143750d943550cd43250c543050bd42e50b542c50ad426508d41850594155051413504940d4fcd3f14fc13ef4fb93e94fa13e74f993e54f913e34f893e14f813ba4ed93b14ead3a44e713934e293824dfd37d) else (if page < 19 then 0x569959d561d57f55c15655589559555954b5521545550554054f552354715195449510543d50e5435508541d5065415504540d50153e94f553bd4e353654ca53254c8531d4bf52f94bd52f14b352bd4a2527d49d5271496524548f523948d523148b5229489520d48051bd46e51b1469 else 0x5ca17275c997225c5d7165c4570d5c1d7025c056f75b916e05b456c95b056c05a7969b5a5d6965a3968b5a296895a216875a1967959bd66c59a9668599d6655991663598165f59756545945650593964b590963d58e963858d563458a9626589161758415f757d95eb57915d756f15ac)) else (if page < 22 then (if page < 21 then 0x61dd85f617985d616d859613183f6089820607d8115fdd7f55fcd7f05fb97ed5f797d75f517cf5f357ca5f017bc5edd7a95e9d7a55e897975e4578d5e317875e157845e0977c5de17625d6d7565d4d7505d3974d5d1d7425cf573c5ce17375cd97345ccd7315cb972d5cb172b5ca9729 else 0x691da4668e9a3668b1a2b689da1e6841a076815a0367ed9f567b99ed677d9dd67719d967519d2672d9c967159c366e59b466c59af66b59a165d996f655993964dd92664959206471913642d908641d8ff63f58fc63e98f163a18e163518c462bd8a5628188962218876219885620d87c) else (if page < 23 then 0x6f39bcd6f1dbc36f09bc06efdbb36e91ba06e01b7f6df9b7b6dcdb626d81b5f6d71b496d21b476d15b446cf1b376cd9b356cc1b256c3db0c6c21b066c15b046c09b006bedaf86bd9af56ba9ae46b7dad36b25ac66b15ab96aadaa66a8daa16a45a906a39a856a0da7e69bda6d69b1a51 else 0x760dd8275e5d7875d5d7375b1d6a759dd567551d4d7531d4b7511d4274a9d1a7455d107435ced73b1ceb7395ce4734dccc7319cc57301cbe72f5cb472b9cac7295c9c724dc8371d9c7471c5c597119c4370d5c2f70b9c28709dc257035c0a6fe5bf56fc5bf06f61bd76f59bd56f4dbcf))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x7cddf2d7ca5f277c99f247c8df147c3df037bd9ef57bcdeed7b6decc7b2deca7b25ec77b01ebf7ad1eb37ac5eac7a15e7c79d9e737999e647975e577945e4f78a9e1c77f9dfd77eddf977c9def7791de37781dd9773ddcd771ddb876dddb176c1daf7699da1767dd9a7641d8d7615d84 else 0x83a60e583860d883520cf832e0c8831a0c582ba0ac82aa0a0827e09b8252093824a091823e08c821e08181f607781c2064811604480fa03580aa021803dff97fc9fee7f91fe37f4dfc77f09fbb7eb1faa7ea5fa17e75f967e4df827e05f6b7d89f5b7d65f567d3df4a7d1df427cedf38) else (if page < 27 then 0x87fe1fa87e61f2879e1e3878a1dc87661d787461cf87321c987221c7871a1c3870a1bf86f61bc86ee1ba86be1ac868a1a0867e19d866a19786521928632188861e18385fe17c85ee17985e217785da172859a151854214f850a13484ce116843610583fe0fb83ea0f983e20f783ca0ea else 0x8bfa2fa8be22e68b862dd8b6e2da8b662cf8b322c58b022bf8afa2bd8ae22b38a922a28a8629f8a622908a1e2838a0627f89fa27489ce27089be26a89a6267898625d8972258893e243890223d88ea23488ce232888221e88762198862217885a212884220d883220a88222078816202)) else (if page < 30 then (if page < 29 then 0x901a3f98f563d48f4e3d08f3e3ce8f2e3bb8eea3b88ece3af8eba3a68e823868dce35c8d3e34d8d0e3428d063408cfe33e8cf633c8cee33a8ce63388cde3358cd23328cc232a8ca63288c9a3248c8e3228c8231f8c7a31d8c7231a8c663188c5e3168c563148c4e3128c463108c322ff else 0x97265c7971a5c4970a5c196f25ba96e65b896de5b696d65b496c65b096be5ad96ae5aa96a65a596865a0967e58c960e56f95b6562957655394c252f94a6523947250293aa4ca92d24b092be4ae92aa4a9929e4a692964a4928e49f927a49d927249b926a481916244790e643690aa40c) else (if page < 31 then 0x984e6129846610983e60e983660c982e60a9826608981e6069816604980e60097fe5fe97f25fa97e25f797da5f597d25f297c65f097be5ee97b65ec97ae5ea97a65e8979e5e697965e4978e5e297865e0977e5de976e5da97665d8975e5d697565d3974a5d1973e5ce97365cc972e5ca else (if page < 32 then 0x99ca67099be66e99b266b99a6668999a663998265b996a6599962657995a655994e6529946650993a64d993264b9926648991e6459912643990a64098fe63e98f663c98ee63a98e663898de63598d263398ca62e98b262998a2627989a624988e621988261f987661b9862617985a615 else 0x9bfe6f09a6a6999a626979a5a6959a526939a466909a3a68d9a2e68a9a266889a1e6859a1268099fe67e99f667a99d6674))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2076 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 28, refAt (2048+i.val)<9984 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2076) : refAt i<9984 := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4930, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2076) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4930, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105626931813621869 156152330081213030 258719603330326290 135742752821282398) (.w4 4441002626580502 12743853128351850 160374038052667438 165441987924398546)) (.seq (.w4 215969379059700326 157845633881939366 292285476093232394 268178382979795617) (.w4 61012065832867494 292108884363513002 133914655878617702 98449487426294102))) (.seq (.seq (.w4 279865405628025994 254666235504533615 12315554694634482 279864198767907278) (.w4 235073016825843478 292244489191884414 204002779884361478 161078958276940238)) (.seq (.w4 114635449656347310 132930004554550566 160238544901971730 101231665363492970) (.w4 203864580578151510 30722664588315826 238058395756201518 131943145562506226)))) (.seq (.seq (.seq (.w4 120267955780652818 12314910342712722 204007216585575882 112950748814577226) (.w4 160656728632265454 215969379054588362 159812290816843174 133914656051760918)) (.seq (.w4 132930056263110998 109566949234024554 84239171627981338 229761214800137362) (.w4 211108408788402 35960114101421610 272962748934325546 12314910449536346))) (.seq (.seq (.w4 279864198767645126 133916635908870582 291963976296501590 135890959369307722) (.w4 226945368809775198 110556472030730690 58479542489779070 230600425579808378)) (.seq (.w4 160095604007963378 160797479005393366 279864198769873418 156152330141638750) (.seq (.w4 58483600352972482 203866844026047382 204002779770980014 160234533346812018) (.w4 156152330081210850 291963976296505106 17247975744184430 86205381773168294)))))) (.seq (.seq (.seq (.seq (.w4 160372354652768062 159956305417408982 98031887920860950 279861260985503178) (.w4 49329814669925319 120260911985400286 165723462853265062 291541854064414430)) (.seq (.w4 131941638231852243 281550351391857194 215966583031006418 135883773880376742) (.w4 156152330082918494 61157127068688146 43424226161396466 58196736073603610))) (.seq (.seq (.w4 66078250151380614 159953041156807622 96198989116019146 114639224953310942) (.w4 169238558743531202 269591556095942766 98592706458261158 12316306317444978)) (.seq (.w4 285774649257167414 113225171368872278 120263712137088586 48208596495175334) (.w4 49048584659736194 70383776760682 165016352267372034 269584044304565178)))) (.seq (.seq (.seq (.w4 292105821832418982 160514603992026818 267055974936154726 135187254716600770) (.w4 279861260985502382 76215691682553963 92396976510928510 61013590373243422)) (.seq (.w4 23436719664203694 131944983890300118 202733823185459822 49048584659736298) (.w4 70383776760682 132928204922357250 160090621956133458 215966741949518282))) (.seq (.seq (.w4 161082596114111910 135179742837673694 292144738604876730 232149396986596153) (.w4 98449354247708102 49476801376853447 4433233031398722 120260912026943594)) (.seq (.w4 166004925087814090 135886170365432198 269872317138182238 115482365773153990) (.seq (.w4 291964684984060590 132935098451692270 33574805411792486 232190568565509890) (.w4 39336160433739953 2604165583667202 160095604010451158 114356912458240458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159956305417404466 204043070894441402 237783071189310325 254668215548054738) (.w4 57633751804481298 169244511387979050 160515999615754350 156152330081213446)) (.seq (.w4 135179742964162322 244364379706822422 61157127255852646 43424226161396466) (.w4 101267797807665866 58196731753335170 65515304492926598 160234511871969110))) (.seq (.seq (.w4 133914655930260486 244394705189671254 43461240343695126 3870854308102693) (.w4 131942123333026282 116322164905151650 43419501829490494 98031118973994914)) (.seq (.w4 269584044343627210 165723462896914894 279861377073616890 291541854064414430) (.w4 235075705475763970 281547353449236094 124203824974337698 161078945392562630)))) (.seq (.seq (.seq (.w4 279861260985502382 259027353789170899 128712625767383150 215969379054327914) (.w4 159812290816843174 98449319909563379 17982729584809639 242849547885543450)) (.seq (.w4 1056083094603134 4433233031398494 7537648279421034 160094057974531658) (.w4 157841974669547514 113789779332501270 156152330047524186 27092106208646955))) (.seq (.seq (.w4 116044396398841454 91270569743550882 88876713889961178 3451592556873718) (.w4 236512826195644070 92542073535007666 76211233353042594 58618957103303030)) (.seq (.w4 101545201056679546 98449320005798718 161920312268363562 159953058370096290) (.seq (.w4 252417742844006858 135886922090877570 133914655930261598 132927883009659222) (.w4 94649351889917739 104360418968802982 2470647888284270 112945057999555038)))))) (.seq (.seq (.seq (.seq (.w4 162627126483553006 166711258135073394 114357749920764386 7674339936505062) (.w4 159956305417405650 156152330245836122 49187878029467742 292248406353970038)) (.seq (.w4 272964028936164042 291541854064414430 55211537352164562 223424377031820586) (.w4 12175104907739446 31315051084840982 2604178291104962 237782697582595254))) (.seq (.seq (.w4 165160332435456218 267055975016632922 159671549030633922 43426412308926910) (.w4 92225496860135106 84097824254264958 22591822300912722 177406869121076438)) (.seq (.w4 4153252750368206 56085583474655234 56648258583201314 159534483742331594) (.seq (.w4 161082952573981114 132927882894446302 252417575293098090 175992845526274995) (.w4 49476638162361378 775256640128182 23010693166858242 255231105376656278))))) (.seq (.seq (.seq (.w4 2609057451150062 115481820188573910 165160332554867142 252417742843482714) (.w4 279861377073616890 135886810398003562 131945451970175070 135187267746994790)) (.seq (.w4 235105318009082803 177403532035037634 160095260514651814 135183264714658262) (.w4 291964684984062434 92224607731392622 127443660725750826 253401844273449242))) (.seq (.seq (.w4 220895062256976874 128704980780784002 291541854065991442 30751693216354050) (.w4 4433254551586114 7530656296534042 3729545589882950 209070420383309262)) (.seq (.w4 160093782978665894 18124008343407010 46514356437319989 4574520296283170) (.seq (.w4 49476638299586586 11610875041087770 70375187350622 2463019866456190) (.w4 126036801003134414 68331841018989914 553041332142 0))))))))
def a0 : List (Nat × Nat) := [(1561,5172571584518329578647380968054938),(2074,8855369481325273227297),(1905,8113595258890418942232544127746193),(1736,4612203994511841959981),(2075,8855369495071316402249),(308,512565513318237945931623899164),(1788,3529503260166251382386357893832721),(1449,9736188027183032205012737350434912),(127,90068884532267570048622626),(1482,72543186849581028438777920),(128,3642921068097462789039860881963626336922019489904944547007406264405226069265819459590)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132932925104652801 165301220366684614 267055975016632930 135886832008761794) (.w4 292109567117041758 261003206428366635 492935583565170 181904382704156674)) (.seq (.w4 116608712280183382 112522454547207219 116041355639982326 117589609750662794) (.w4 238065345212122162 49470814183693346 4433357585448974 169245078343980466))) (.seq (.seq (.w4 165723462897045970 115343281762275038 98587308633694318 57633013115719166) (.w4 135184725125828374 159956305417408874 46522644689035026 117454021017701670)) (.seq (.w4 258188263229820250 634970151649402 166142093255573510 267055975016632934) (.w4 159671544735666626 124203825189818134 49372214728527582 178954955756208709)))) (.seq (.seq (.seq (.w4 39061471510201398 21041549446283470 492935549485498 3870407631372294) (.w4 195420430032371818 68472458251799954 117454026376677258 98025496783951322)) (.seq (.w4 22878747719044554 165160220885322962 166004924993049202 159956305417411590) (.w4 96198946079838570 291968460281024222 208645085384482926 264841665863945986))) (.seq (.seq (.w4 6833003129018865 190210445876201458 68470770335160362 281548895274992546) (.w4 258185913888610434 267054287008763338 156434488022864226 156860471549563498)) (.seq (.w4 156152330140324274 6864472554540822 102107970711787037 67204210180818562) (.seq (.w4 126033429503739746 6833651706168294 253401432043494286 7249172519388506) (.w4 4855900801402238 352022006138370 70375187349518 3870416225108082)))))) (.seq (.seq (.seq (.seq (.w4 120260929139441770 57640082582347342 96202983472568106 157841179978436354) (.w4 156153313688621526 267055974936154726 135222439222776258 13445771104032037)) (.seq (.w4 165723166549279414 775566030053483 165723166398682406 128994238417769767) (.w4 291539079412125026 33144943425389827 17389881545688522 120549988985511943))) (.seq (.seq (.w4 208687407925633134 208647421779976301 48765546426211822 291542756007547762) (.w4 54540658169159786 243264763692128222 54823746973048230 258324924947570354)) (.seq (.w4 156434488019452846 267055974935630426 192431215546536386 243836097414759398) (.seq (.w4 258327338635824870 291968816852963670 41166907346327546 243264763692128222) (.w4 48350759731527682 157979168561497454 135183406548064042 258363901726888286))))) (.seq (.seq (.seq (.w4 120545595370180325 243871780207530326 291546312349257181 98588476914310503) (.w4 93950354726391102 160656758637269566 267054347138437578 279861544474317398)) (.seq (.w4 189194450883121794 40747379329795606 182047508424363170 96478557161462942) (.w4 219061733996824262 218503177928117822 9507221533431182 258327158138798458))) (.seq (.seq (.w4 48913709689408782 208648147628392458 40322546891948254 162488854157657174) (.w4 156434488013556982 166004924993180250 291963409362657042 267054265585700610)) (.seq (.w4 219202050523305771 61012645493938434 219061733996826138 160234511871970878) (.seq (.w4 48387052310039798 208363898166118133 60032869142041622 291546247820022230) (.w4 105490827698998458 58484383057516570 61152476715097586 289294697076034290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 243829174046886574 114631068677374222 160515995439141318 114352767929752998) (.w4 198372709072929039 58337473577294362 160090931028756346 161078953982104022)) (.seq (.w4 105488345165563594 102107970745996806 67344668496561790 160234516080428926) (.w4 61155354541101654 276483527004561439 116462996972965194 289293387061861618))) (.seq (.seq (.w4 160655474444273354 267055974931042762 120545148697907650 89442325896994910) (.w4 253828115699928422 71710472777957390 276480138138815414 160234451794596414)) (.seq (.w4 156434483724620298 161077545238860382 33147318753102510 7532949854424418) (.w4 264837650191685626 119564160955784425 76075503960001866 120690700638423994)))) (.seq (.seq (.seq (.w4 217088948279777818 252417575334644998 120542670352096750 267054265585705066) (.w4 263961114997530718 276486876999125742 162486320360396798 161077545344242006)) (.seq (.w4 120542670492339382 269582948966015070 267054265585705066 119699963549490147) (.w4 104360530550398178 164319455387911394 162627057761982462 165441962146468438))) (.seq (.seq (.w4 159956305417411590 33148594204250754 167412364418682210 119423255846232107) (.w4 277044054452799426 119278674334124018 72015913983203 110697974090767898)) (.seq (.w4 272117718364785018 44973807513701734 167838296163162138 269726890622782630) (.seq (.w4 120545298872075182 9508677637968326 159954746415062510 63093811683859878) (.w4 68189372739028610 41030563576878102 276480133900861450 218501575697305994)))))) (.seq (.seq (.seq (.seq (.w4 128986919795496974 160660074318339662 156434488019456466 291546247824609882) (.w4 291968146611834034 269766730654488570 154749026985512433 216671988567575714)) (.seq (.w4 219065775478475446 9508011893788222 115616570408377838 162486320398407466) (.w4 267055974926978294 135187254850687426 109566618443812018 108023523548268658))) (.seq (.seq (.w4 130115813119429114 286052684117778446 215966583030876306 291546247819500966) (.w4 77230699621584050 29634052608168865 214845016179162 100982221212682010)) (.seq (.w4 190916907832250942 162627057709288094 267055974935630174 96198989036196290) (.seq (.w4 61012924835629806 32869906811126118 134197131738553838 223247395606958422) (.w4 282393200039496174 247208325497947782 117311012440709118 58479546924340742))))) (.seq (.seq (.seq (.w4 269866489829722442 272968757530533358 165723441418146246 267055975016632942) (.w4 25125260287873474 96198988934745882 252556646487231214 134197320612120154)) (.seq (.w4 208645085396013398 289293386182533214 120550427069712074 128990003564191374) (.w4 208645085299279450 135187254735475146 98588683141682987 291542747388120582))) (.seq (.seq (.w4 174972650383805102 124626673304535734 243835178367911818 166145645239410718) (.w4 159956305417409126 269555874715470510 94647453664089154 95491723785732106)) (.seq (.w4 117307915807691146 160092013516887558 156434483821875658 98026596399649374) (.seq (.w4 161643083900493586 95640024717921210 160372723824920398 135187254825128406) (.w4 77238237368748718 83705457553907181 0 0))))))))
def a1 : List (Nat × Nat) := [(1292,21269940067695138971142206868649385995),(2073,316951037953367155718939484207),(960,1080977719888339017),(2074,2596430713751218802468630367969291),(1353,82513910068653795645456418),(320,4198966387804196109619258341048336),(2075,7707939609857672992892655361335325),(2049,705084008051301666558353588234250141016075),(343,34397912398679086440776840850606063632),(1732,36890296136798115190012599664250568734),(2055,125433691660398434180030537),(2058,1269059723035913614140312943471768575957405408307236282384),(1482,594273786191999293576408580125),(178,512569140169425206671627763740),(1955,18910463497575484126076110950908751145866606395420),(548,12053396342897233137587418284786743531230518984876114372165649),(594,18727240536909740262514387263924618741163489509387)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65093079190014281 267055974931173838 83712161833095618 261989356651224557) (.w4 58479323586039046 83670449080698498 117169059421165454 190493531387529362)) (.seq (.w4 122800160977781430 160089659709529742 156293746239541706 267055974935892318) (.w4 161077613928976834 110100300408883886 238767228631190254 110973530439226994))) (.seq (.seq (.w4 58760733973613450 261985735912524418 353336402845166 117307915769283806) (.w4 160092013516887558 267054347140272586 291542756007809366 279859487128883682)) (.seq (.w4 71547952859283 118720337124066114 114632773878484290 269586208815778222) (.w4 164319468182767422 105629564735394290 160234533347068654 116606096762671630)))) (.seq (.seq (.seq (.w4 279859487128883682 166145670971071810 159954746288837214 95633131483370086) (.w4 269555346245748350 213712743202231694 35119971244773950 260722809483887790)) (.seq (.w4 77196297010093218 162627057668529474 156434488013558386 166004924993180250) (.w4 166708436435933178 279859487128883682 89864182805858451 68472527081246354))) (.seq (.seq (.w4 58479521039977262 136027603705469466 43558473928477626 500288638486122) (.w4 4160472720015362 24418351777513578 160091884520803682 165441691572572618)) (.seq (.w4 267055975016632934 96198989152457154 57640042805960466 275214514384342322) (.seq (.w4 165723441418146418 159956305417409134 263504162581454942 124485935664531046) (.w4 165723441418146418 159956305417409134 113794708681629790 39202676919836142)))))) (.seq (.seq (.seq (.seq (.w4 214980166591250662 160088925253606726 263539487579119710 165441987824259694) (.w4 165723273969865054 29347388312100262 114632774019386690 65235375724364746)) (.seq (.w4 60172562863689034 194153539309346286 25263558173594514 85360664938086402) (.w4 44972802326857550 160656728632265990 98028576338153930 57637067640872722))) (.seq (.seq (.w4 215966449891480178 277929504984469954 118720341414579521 68472337956537290) (.w4 281552477359508666 115616583380179774 118438140787888870 116606075170656598)) (.seq (.w4 279859487195204270 352618998728046 77196348608546014 71712117862368970) (.w4 135183131574476270 267054347138962050 110092638080668106 202170138831686946)))) (.seq (.seq (.seq (.w4 92819545507039066 261985735912523398 353336402845166 277890992011412702) (.w4 162627126483557698 165441691563266674 267055974936154726 161079143082955202)) (.seq (.w4 98028769609190062 208651725352274066 277923114179432194 104358855614732825) (.w4 114638911537481534 3312671874154542 277892873076806506 160656728632264294))) (.seq (.seq (.w4 156434483727897034 215966741949518430 96198989029907878 61152794571246758) (.w4 279860621104979598 89864182805864155 68472527081246354 58479521039977262)) (.seq (.w4 136027603705469466 118573097064005838 190488192636886026 282812096670539702) (.seq (.w4 120545513532227954 61152794571251418 160097291968909986 165441691572572618) (.w4 267055975016632934 208647452074381762 275255883482993122 66783410811770089))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160372375940826942 281518642718904790 182469738053961390 43839738405655714) (.w4 58483601263759754 124908019258040026 57637338223809390 119278957809959606)) (.seq (.w4 160234516274154922 165441691563266674 267055974936154726 208647452074381762) (.w4 275255883482993122 48204069431221105 23715604670514542 182751208735707530))) (.seq (.seq (.w4 58618948547320346 267897393295984462 160234516109139774 165441691563269542) (.w4 135186898262364774 38321359549829602 53696821687681350 14994635035319746)) (.seq (.w4 50033841674982158 496384547160070 243273139098551658 23715274138522446) (.w4 57640331821647114 275217735609814442 165723441418146138 159956305417409134)))) (.seq (.seq (.seq (.w4 208646884993081438 76921195793522319 78596024895138 39196801449007994) (.w4 159954746252399474 57638613844298422 160233111803861058 156152338727244122)) (.seq (.w4 165445067416084574 189088866679952459 8093477243913758 257764543235427586) (.w4 76918593175357178 269586243204351650 48912202155760674 182752449771012106))) (.seq (.seq (.w4 6122447992194618 162345578569728014 165721955365097986 96480429699043950) (.w4 118439137057375942 258048852889901070 156293106283908266 291542472519258462)) (.seq (.w4 182787861984252506 198796892877167285 166566367339676962 74241866434287030) (.seq (.w4 125609988660331494 59748619596007162 182751156967120366 68617400597551170) (.w4 162345578449406646 162486380405264834 156434487976861094 135186898261840474)))))) (.seq (.seq (.seq (.seq (.w4 291542472519255654 31878087161058379 118436848004305634 48912202337689070) (.w4 160093714145804298 162204845298749958 156437868158849546 134194954055389790)) (.seq (.w4 216778350225461590 228350587599291274 118009945331374427 204563049800734006) (.w4 162627126442529846 267055974936154730 291542472519258562 244006371623242482))) (.seq (.seq (.w4 228354801867890401 134334523277122326 117587582417698822 175155554571978090) (.w4 166567784825036226 92959711764352122 67626139178043014 67907876297574262)) (.seq (.w4 175015491440019146 263536283616218610 57637578700554934 275216253849636286) (.seq (.w4 160234533346809642 166144167829901778 165723441418146134 159956305417409134) (.w4 208682636446474002 98588476839364449 275252241410755766 120125229734235589))))) (.seq (.seq (.seq (.w4 117587599856698542 165160401140913158 133779523378549342 135461423936639318) (.w4 267055974818062430 41452547388838338 277045531843431658 71573497648455674)) (.seq (.w4 8097982846541390 67346266426117626 235103758917765498 47364725541244166) (.w4 39900325677303022 156434788665070022 267055974935892574 116605134679118274))) (.seq (.seq (.w4 161077979146817290 208647348869074650 124063087652279371 279864825795517902) (.w4 278066858008846430 122060289431116445 196406064983384002 7537893106451718)) (.seq (.w4 267897595366408242 33008642700281542 62982034195160558 159956305417408862) (.seq (.w4 96202970441780994 3738084129312474 85752800679363106 109989278543710798) (.w4 89491950 0 0 0))))))))
def a2 : List (Nat × Nat) := [(594,4594232569025928154695248258550413653078188060),(548,3205006999102558012232769577951260),(1974,410087131399272234635101340407576245397709659568308241),(1293,10425468055743859319397369614974987),(1622,8965330181780500333866585116213306),(1482,72543186791015538766651438),(1955,125132124297295227828560019),(1298,1272674903572161916144296869934),(1327,82209649251188262345777163),(1975,745984688364716107561923623286247554359361),(682,9391387066942050736607759634219066)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160797483240594461 35122341039409150 98030946057684558 58198737699669830) (.w4 120122042869028030 89442030456211814 105484944477982478 102252960217763078)) (.seq (.w4 160092735111366270 215966583030616534 135186898256731558 161077979146817290) (.w4 208647348869074650 182788390016581738 61159267078834017 131806234966428402))) (.seq (.seq (.w4 133779523373699542 182789180410237270 71251395937341 122091504337096326) (.w4 68050713929255414 243835178323086522 114492955458609182 215966716174864854)) (.seq (.w4 116605134567447974 279861260985371310 278070989768950666 266771575076232033) (.w4 267055974932881034 135463391048307138 125894448724648030 272968744839846667)))) (.seq (.seq (.seq (.w4 243546621151743318 217373816155610898 70482592596194 128572180437736978) (.w4 291544074543235978 159954746313346818 58625265538014630 267895636654364170)) (.seq (.w4 13027011730279138 133773918443344330 288199033888510294 499257780405553) (.w4 275360238242827526 165441691571651050 31883674738298086 5420482916949651))) (.seq (.seq (.w4 12175800847763262 31321265902519934 240598722926415110 2471330730544582) (.w4 271697387254259450 160234533346808270 156152325846671122 52432980076986474)) (.seq (.w4 105631888143882274 125890724870819598 135465409676779230 215965801391661150) (.seq (.w4 288131500884562370 89864878690732782 278035449044340494 265542823563170890) (.w4 218780563933040261 61013366968753566 217374009551817894 125890724893098210)))))) (.seq (.seq (.seq (.seq (.w4 215965801317080798 291544074543239618 223112207115034022 6263984441464842) (.w4 636937312469338 261704939481144362 120119521730304694 98449096733957674)) (.seq (.w4 162486320353316622 279861548777542158 133775898380407426 38632554478375254) (.w4 217370650892369922 125890724893098210 215965801317080798 208647460641509826))) (.seq (.seq (.w4 265544558780424286 274798740115365521 120127776457170414 34129083839086962) (.w4 128569272886562298 156154610745413338 291542588607109114 115618631090802434)) (.seq (.w4 3737620344408362 108582401797590106 1620274524392006 207384461085969226) (.seq (.w4 2466692173600870 160656737084440938 166145567987667462 267055975016632934) (.w4 133773918447145410 114074449600123222 135182410016169078 220086788084402926))))) (.seq (.seq (.seq (.w4 88882439304842745 165159580877654970 156152325786242750 230569906659991314) (.w4 160655337005326366 1448137605059026 39201135054751094 35683587099139166)) (.seq (.w4 160089878706586090 156295648904288250 165445067416080734 246262543682281183) (.w4 215961751044693725 235074893604003238 203866749536767018 246224258361794030))) (.seq (.seq (.w4 160656728494509510 135186898259218890 125894599195430666 114635449656218698) (.w4 59892109091638566 39905664518496255 45253096150990850 1763988316946926)) (.seq (.w4 159956305417404630 56513631982551994 58198037555777286 231589878758705258) (.seq (.w4 283095023603355298 43559517612081154 157984425754172662 122098492197904018) (.w4 1759448396661690 61017928480263622 274793612000566862 160233128948340802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165300954075042318 267055975016632926 135463958013350338 279859431354736734) (.w4 132789743886077434 220083012806448938 272966855019797997 255371838578820270)) (.seq (.w4 160233120403489946 215966720465900042 125898580484755906 216107178760410186) (.w4 353095707590942 44121221964432606 135183406548062602 1626007210398046))) (.seq (.seq (.w4 30470755241888938 131801643555816914 68758760871763438 31032738826751430) (.w4 216103751259455498 156434608236466570 159956305417409118 291541841159986962)) (.seq (.w4 156152325866851834 113794765640735835 173601682715511186 124063087493978970) (.w4 159954746292769230 164316594787131154 162627255309242718 65796697958063526)))) (.seq (.seq (.seq (.w4 161081848859788926 160093782969880282 33572971477375835 246650963358060194) (.w4 215966583031008598 291541841183055270 183314154380499435 275361269124497410)) (.seq (.w4 61017524736033722 114069845520621134 252416248191980038 279859431476236042) (.w4 165441043023467070 255373148435449466 162627057770107362 220050581390822578))) (.seq (.seq (.w4 132789743886077434 215966441272055594 233385549822500262 246368582012442422) (.w4 255375347418073466 161079632554956910 160092975494270534 165582420564971978)) (.seq (.w4 157946571027451650 494065161409942 183034380011765762 216672031298356398) (.seq (.w4 119841650212800074 156434488019456458 7538352805843546 159956305417408826) (.w4 230851381684146986 85223629611139994 62840553472860014 228489041271003202)))))) (.seq (.seq (.seq (.seq (.w4 272964454114335910 1764486632904814 160656728588882230 162204862478881286) (.w4 156293746193535498 165582703938048350 215961905933524754 76180881976401318)) (.seq (.w4 225393697013827202 272964372528171466 9084012628614638 42156154129809686) (.w4 56653507201533082 162486337455985094 156434488013556982 114358106467537498))) (.seq (.seq (.w4 159956305417404630 114072624371009222 85501294864407103 46237279497688850) (.w4 267054347138174222 212481113995546974 58479027212982809 91411809828800122)) (.seq (.w4 116326017571032362 9782739434012930 172904557871959726 162486320275595118) (.seq (.w4 114354296831545694 159956305417404630 156152338731571310 235073836932341854) (.w4 91415507795643434 116320515648850378 255756183336718790 62279403111516886))))) (.seq (.seq (.seq (.w4 62983120617151006 163046164913523262 162204845298883098 114072821935837710) (.w4 255411897599724214 235244612547185445 59182027352247098 207801214450731574)) (.seq (.w4 252417635552922550 69174337484819626 43953075103014674 280283529189459318) (.w4 165441691666554646 49052969856179991 247453186916287714 156434539589471494))) (.seq (.seq (.w4 64113537932169822 4575744433524122 9363013743483950 90989653305919486) (.w4 212448253155019146 48912575882528034 10211020646580234 255371791176368142)) (.seq (.w4 157141950709303754 160515999799512318 166708603836633614 267055974788566194) (.seq (.w4 256355196997407170 279858606677234122 272968585825028250 156154958731742950) (.w4 58338847013052510 146377590 0 0))))))))
def a3 : List (Nat × Nat) := [(682,42373909289036638634271533540995899450),(609,323969917338749987395864831659962028802079),(1482,8855369481322454589486),(1298,62569475199418226728656969),(1975,24427140598086959827445753570526347276),(1749,42208100632616142769307493467816173715),(1886,2981828686289912088311249215152145),(2047,557135587153543970841259286670),(1956,24427140598086961081887400978230272029),(913,8855369481325071900718),(1563,34397324176604167358763974823160029197),(1679,18910329693102299059731714971475763289687473758220),(1509,11551264973481682820185080154464959046078581230427436638224430),(228,2709643701214693092385076796199088074458965417347619594269),(1814,2854805759488520478769771840419723972138500142),(1989,32070607214614660370141425451837677597),(348,1302351611640434184534521913378),(1640,1269050743569563925686365076009116976130460259306713636893),(1116,1349430209466503571767444193386)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71992171094935661 93945492770854674 215259592732906046 267054347203972386) (.w4 165441962146468186 256355197062815506 161076419908407754 156154958731742950)) (.seq (.w4 32158792255905886 58480044930959738 40187727913222154 214983134264100130) (.w4 272968585890043902 77483200862163426 160234516256589742 252417729949929814))) (.seq (.seq (.w4 7532945559461650 220047944522602490 289855730509384874 226100768783011350) (.w4 39899092981187118 114072508317369466 17382941940845238 114353274506518194)) (.seq (.w4 269587540423677946 291542472517688910 18789921476614403 44403276774970374) (.w4 10484945030414358 41448781615137058 269871008216717770 133352350088104686)))) (.seq (.seq (.seq (.w4 45388864600088242 132508410727308782 156151187587144254 114358106574099034) (.w4 159956305417404630 135184724974049390 117306481322007103 43563602174871618)) (.seq (.w4 73918787946418 260583686817908722 23855745280442474 287324097500089558) (.w4 132508410584699362 156434483722392006 159956305417409118 175330441406521438))) (.seq (.seq (.w4 85359075757463829 102389969588128222 163047956063127166 117312477126531610) (.w4 43564813355648090 160234533346804846 156153206316274138 291546247824609630)) (.seq (.w4 267055974788567682 9675996560822722 119703167559340605 3731027582327926) (.seq (.w4 160230620491481090 252417734245028366 279861377073616890 161079405009375874) (.w4 217095102957002163 215966565959015662 261177083825298854 3734510571159825)))))) (.seq (.seq (.seq (.seq (.w4 219061914522032390 32441015666679218 116746636560112894 267512130578092374) (.w4 71567622121134541 269589739414030794 279015599002291886 134196873936314342)) (.seq (.w4 160659056518438322 156153206314701258 135187254850690054 126283926017873706) (.w4 291542472519259210 105626197386236791 217091434907896970 232009574412649370))) (.seq (.seq (.w4 58479031412395122 160656728635939354 162627126484079050 279861544474320294) (.w4 161079404959703134 32443814909678666 267475176690359986 267055975016632778)) (.seq (.w4 175292031668130242 260580799416996938 9648744993456806 165582725408167734) (.w4 159956305417409126 33574267241730934 256356966688300526 215966565871714578)))) (.seq (.seq (.seq (.w4 175297438920285606 219058628624941331 1760243166944494 116746632367117266) (.w4 267055974935892594 3205267781652930 134337379444788317 219031094921072982)) (.seq (.w4 276482268515866974 204562929570093082 162763002135778018 85219923000627838) (.w4 58759814852446802 67204214475654778 68329916974569558 9644351302470106))) (.seq (.seq (.w4 162345595672138614 162204862479143370 156151806157066762 159956305417409122) (.w4 9679192256880402 32446371442007729 245098345434389718 61159267251983382)) (.seq (.w4 9644561788112366 160234533304212030 215966729055703506 291546247819500966) (.seq (.w4 236407719711805186 125470479556614929 156152287131538006 104365438632828690) (.w4 213715444743734958 58477712973303046 56650496499324942 160234516128145034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 252417459366993318 291541772434345730 132507336820855266 123638177986056534) (.w4 281519063670528574 23858477008358294 215966441253706594 279859487188262310)) (.seq (.w4 61011528964150339 253401376269339982 43839738405650546 160234451746364274) (.w4 165441691666551310 133211956306842242 132507281046708318 123638177986056534))) (.seq (.seq (.w4 187080876089481790 119841590095577766 65240001416726190 235103758917765954) (.w4 160656728632265990 267055975016632778 98026596399649218 279861260984192442)) (.seq (.w4 100700647288771607 58339157203684146 192601269362558598 118432325446995178) (.w4 128571398804935746 98026596521152202 208647370418621882 240561074486186326)))) (.seq (.seq (.seq (.w4 76354096855190766 233696392671201694 71709729669319310 5422265458690966) (.w4 155025871761645038 175013206656617634 4011179486288738 93945492555497490)) (.seq (.w4 157982845094003942 156434788667298250 133213120271422046 98026596399652958) (.w4 68472501229522614 279858589502734406 267055974896697618 112667254094664130))) (.seq (.seq (.w4 116464332629806350 30476553390064874 31034276232758514 117313237238092298) (.w4 267055974798132478 133212042128986562 57356467559833694 225716644098674374)) (.seq (.w4 222016705844153141 69883050025754482 51587859367136890 44543425806532810) (.seq (.w4 129408363467968826 126882132245548694 115616574703476206 215969379013824966) (.w4 123640875113848230 121676099371077302 108019416452140366 248049988703947258)))))) (.seq (.seq (.seq (.seq (.w4 495804586721486 4157788312240134 175010685332553838 166144167829902534) (.w4 267055975016632934 96202970439684546 123638177986054882 235103758960889218)) (.seq (.w4 163047492017656262 156152287191960838 111293131900916354 60171166927881457) (.w4 81842244672495086 101404192945276546 102530376360986446 117311871438882430))) (.seq (.seq (.w4 68470881993036866 162627057763947542 161077979001197186 156152287133239982) (.w4 236372384830529298 76070911505831722 115617631350099182 187117665707169206)) (.seq (.w4 182469810926585122 215966565850613662 161077828812083650 218496679541411510) (.seq (.w4 291541772460298586 182506387007541850 85360664928128661 58479941858954478) (.w4 46239439863485878 159954746292243718 56651604452643298 156293870880757826))))) (.seq (.seq (.seq (.w4 165305077222150494 119808498349317542 65240001428921186 267055974931173838) (.w4 132508118506607042 272224612774383958 48206247034029734 261991061625575042)) (.seq (.w4 102388535025273482 213711213950206066 182471863958835774 167128771993470538) (.w4 180921616997094046 161076991124111634 160233674328313274 156293746333520398))) (.seq (.seq (.w4 166004924993179998 135183445225578258 180960439170176810 170082240405641997) (.w4 162204845300978118 218499832103113226 156297877988773606 165445067416080734)) (.seq (.w4 207805153092211343 58760227192900690 160653855211325058 182506301010809306) (.seq (.w4 163609110551398605 118157142523578938 129554697244186346 33289164192154982) (.w4 53551857762369538 182468140184048434 182506438406637970 0))))))))
def a4 : List (Nat × Nat) := [(1855,2152222021618594152588139253616941541181595660),(1245,62569032396480268894543902),(1900,2609468976093275774980705943064348621394919453),(1950,694217571396790244935585524020225065861193),(1679,594273787225170084090198884381),(68,512565211160556507767467671582),(1329,42207187800372442176297108822202851392),(1285,594273787852485524069632294944),(1187,6369181751303127475106810849124378),(1296,216742108610688503210560049633064966449950117292034249062429502688613612024739152182644237275641497382981331156947337009900563241518073311652583198708983332332707426579204507801139647564122030091)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160379234948420673 165864088716251606 159954746378228334 96477646469403266) (.w4 165300954075043906 12034440583123550 50033433417286038 49047029775009218)) (.seq (.w4 56650401972559342 61012065849904870 267058281324420882 213710406691882435) (.w4 45389422799557350 134200868158643694 116743608531230718 165723166540108118))) (.seq (.seq (.w4 159956305417409134 51900563317530386 240599233966317037 281692050843308606) (.w4 216669016200250358 161079632667023458 120548343945697346 116746709574682050)) (.seq (.w4 165441962146468186 291542588607109114 279858593796395650 65798119657086791) (.w4 160656728672771818 170262092191961546 166141333266174829 194433660236567142)))) (.seq (.seq (.seq (.w4 70392407065982 165441691421311102 225391631072793667 160092472902489946) (.w4 162486380405264902 159956305417407734 262871341045845734 134055913037961373)) (.seq (.w4 69880146714368486 71146109737834966 162627049176106646 134196809622424822) (.w4 59360801098375262 113787502873215073 74386778582748414 163612520736294526))) (.seq (.seq (.w4 242427202234159654 162345595672138190 116746705281552842 114076274918494850) (.w4 134199863155034538 156434488139649366 215967442028925530 166145662476426662)) (.seq (.w4 125611681067861655 58196959592256206 166565662970939006 41026685160329746) (.seq (.w4 262832080645193738 216670931911115442 87051331435693642 281689564060786158) (.w4 166144167829899170 165723441418146134 279861377073616890 128570063027511390)))))) (.seq (.seq (.seq (.seq (.w4 279548433865054782 218496679578109218 165441962146468186 85501295009891991) (.w4 123504226501199858 2464716483396598 160660173118180658 252417648349745610)) (.seq (.w4 122793705700663058 215966441262748746 124484037376414146 210305516660007006) (.w4 124311560994750958 187677201071146370 161922030223301722 252416454414768022))) (.seq (.seq (.w4 124484037329886994 156152020903993438 255480794251593414 77436128920566) (.w4 213714890482456298 493532702380426 50033562282957486 122793705810763246)) (.seq (.w4 218499866431920142 281689881957041738 156293746236264906 215966724769255774) (.w4 166712452130610598 236372535339716354 122766871779021846 279333495394735178)))) (.seq (.seq (.seq (.w4 49053815773005325 246225430757318126 291545856979965002 279295643785432358) (.w4 494244633222930 222894725952772286 24279504028110361 219060956657292590)) (.seq (.w4 251433757152446518 222866039901587590 161221044446630626 162767885449630250) (.w4 85219424782717566 59182113226820178 58196731767884342 61157476198451062))) (.seq (.seq (.w4 68756746431695322 42155686124527362 160372096875173902 160234584886940102) (.w4 162486380405789138 156153313647858190 159956305417409126 117167573542313746)) (.seq (.w4 269584185917740951 98028855466466182 281692566321302994 215966441296695750) (.seq (.w4 291546247819500966 180925254798085890 3731242263551815 2471133243441198) (.w4 160092691926160102 267055974935630174 114076631597388226 289990889848083299))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3737087699517442 1619209276036514 165441962155512406 157560430879248998) (.w4 231977049743628318 235109716030589306 160797470415851974 105628572550894090)) (.seq (.w4 109566455276997086 69878630497585418 160797478971050278 74383106469955879) (.w4 116320511425187246 122936710814571190 246643189330546998 353336225766434))) (.seq (.seq (.w4 157985374903928030 253682902682507706 124626492748270046 182752956694859170) (.w4 165441691566936546 236374979253313298 217233125896424618 212451465753730054)) (.seq (.w4 128572292138867830 267054265585700610 162769147106792470 111682277418671738) (.w4 58197552124333126 187816989351937658 134336030807755230 269585002011889086)))) (.seq (.seq (.seq (.w4 160797483260254102 116746709576782338 159956305417408854 128570063173132050) (.w4 160238227108338238 204533239405155350 232010832903213586 85219390422977638)) (.seq (.w4 92115492944021110 162204862479275694 291541269954892298 279859942397511586) (.w4 274548420800481758 79729653420726357 163466839759195634 242423826398908002))) (.seq (.seq (.w4 214980063302714290 19358592385882614 247210241019806830 3876227312058374) (.w4 23860345230917738 274516698089193518 123782720618826478 160797466120621798)) (.seq (.w4 156434483727897098 215966741949518430 291546247819500966 281693906446257734) (.seq (.w4 212447364156953034 173601476506456939 235527766726220314 194851059300635022) (.w4 1619209276031086 160372466230959598 165441987920204230 267055974936154726)))))) (.seq (.seq (.seq (.seq (.w4 236372535406039490 180922931363388534 158722039139602178 201192741543542889) (.w4 215961751149412398 122900634279157158 253398021752555814 11893810277581110)) (.seq (.w4 247206736185982986 117306884977137662 53136628935498794 98449319914179038) (.w4 124486055925317702 174871245041766814 180926637896570774 165441691567069758))) (.seq (.seq (.w4 279861377073616890 236407719643390046 92257183915252957 83957597732930946) (.w4 51305757434644774 43558263383459182 57355347835815134 253683117473335286)) (.seq (.w4 112945057860885574 160093787235486446 267054282713665986 252417742843351390) (.seq (.w4 279859431354731986 123786951208274054 92507457245352278 116321503587403398) (.w4 84234356779064242 55102521321000082 31034323649102130 35676964299407698))))) (.seq (.seq (.seq (.w4 231729095792854238 160515995438877958 2468483321895942 156152021008190770) (.w4 118435477882478338 124487082451998786 165445067416084574 232006292982110531)) (.seq (.w4 58477837387896666 8099348614025790 253681051686601902 272963985776905578) (.w4 160797470415851974 215966724760998414 114635771803147686 161082579056790994))) (.seq (.seq (.w4 255481468634729918 240316328768635370 31173356010411650 8092420653389754) (.w4 49051835945649326 56653507157628942 156293943802531110 215966724769255774)) (.seq (.w4 279298633178881446 45392605376090594 3700658984127954 23863506167070722) (.seq (.w4 256356816112517166 279301287570773738 215966733359976906 19183225689677222) (.w4 247205971911706158 171067896856908094 192249950 0))))))))
def a5 : List (Nat × Nat) := [(368,1269050743569675432138438458654021372980516751580212723728),(1209,4564054729962459479509189950332956),(1296,82513873224705796567801890),(1867,281787699039367947912421110061790256783433),(421,1416267480233946123694306194662907273181085710),(1204,2576175539132138794012910855405579),(1984,512565513392006907825133699100),(585,2654051408185142155648938208020981970201067548),(1950,4198963925829052148949952945438793),(377,44432230057273941905629201),(1679,72543186917135020030541856),(1802,2308389855115209287324775051826734326199099420),(1466,13829824328722571763499611511775011619401174108124204051941428875049860213014813172585362918712559777387749924872)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3871580202800873 33567276319047686 114068114438820726 165160401273953398) (.w4 165723441426403954 128567821163762286 215969902892751422 53521729739365798)) (.seq (.w4 49048279560160782 217089304715925502 156434487899391242 48450545893970522) (.w4 166004924883993918 75931265923712319 88178378053851054 8941630397288110))) (.seq (.seq (.w4 214699009227293198 16537133934903706 212598743040150 105482758260326402) (.w4 43841074135499994 160234451794596414 156294051173306894 166004920698212702)) (.seq (.w4 7534371218723458 23435156339628026 12318269266267690 134196130863711942) (.w4 12458946619576662 253685621380813686 267053509664643646 105521855598108766)))) (.seq (.seq (.seq (.w4 85357293159914021 262969781596261674 45107776133596478 127579248404401414) (.w4 122513845553799098 96194453406944610 54539872152261090 160097120015685354)) (.seq (.w4 215966724760736202 291546247819500966 128570909246426298 120512774173431594) (.w4 272960738970770510 7814510703746482 39900407441330570 165441691563397642))) (.seq (.seq (.w4 291542588607109114 262835589704878235 120509694827500950 291542472519261774) (.w4 265789827132982531 92114466466892150 116460772085795378 191338935727363566)) (.seq (.w4 32441011230414110 53552257289096426 56653507038352650 212358230115586) (.seq (.w4 43841061249286154 115056115955603454 114490176569410246 162486337455985102) (.w4 156434488022864226 215966741949256282 114639581439139238 16537108072303822)))))) (.seq (.seq (.seq (.seq (.w4 51300332821742286 25018452934723070 156151960794631533 131525571841791743) (.w4 160234533346808906 156151806155362770 125333805293147967 53551604504137202)) (.seq (.w4 56653507201533082 160231071477338998 156434488013561254 279864198772494938) (.w4 53974310802235486 253685621402173442 135182281238058794 156011081440068295))) (.seq (.seq (.w4 126172083981458502 8943567403680494 13159945344064758 231730976990238518) (.w4 125611144216387150 162486328865657294 279864198772625750 7812577732796510)) (.seq (.w4 175289806763399162 43839738398311282 156434767289717130 232711569568340231) (.w4 209066280029064730 267054274123467946 156293746193535330 113793317257056866)))) (.seq (.seq (.seq (.w4 160095578332269238 252416248189882818 30300675632597746 8936931466875202) (.w4 114074114702646518 166567797635488054 59182280750995586 209348790005728154)) (.seq (.w4 98588476926400598 43839738389010694 216670184431092890 175290270674392470) (.w4 116746696689783238 165300954075042418 215966733359452766 114639224956853670))) (.seq (.seq (.w4 48625100730468486 209384562680202750 47927142804953065 26952043080647122) (.w4 166147341902610686 56650453432603234 42155922347071554 211585322648730)) (.seq (.w4 156434767188133082 85079224309023479 131523136601524546 26673303864017846) (.seq (.w4 96477410402045466 160797483355147654 7537996314905846 45111246496929786) (.w4 32446392978672311 272965373255290186 42152142720143842 45111186319939650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 220043443159632822 24987293053550806 9781760144639486 162627057687003138) (.w4 165300954075042146 267055975016632926 166712452242280898 128570909246426298)) (.seq (.w4 77517470407137066 126171160511453445 125334505164309970 98449319962941438) (.w4 267475455756671418 160515999674078282 252417734245031334 13165275368857362))) (.seq (.seq (.w4 13199029592326498 110551623047780021 67204210180818562 61157476154940454) (.w4 98449319914179038 12455669424000498 206393869649910902 160515995439143978)) (.seq (.w4 279861261012242954 128570063027511390 251990676073716286 194717837882890282) (.w4 113226116267840854 61157128336246390 125611693814909402 159953058370093450)))) (.seq (.seq (.seq (.w4 166145383304073674 279864198772887898 156152338653056186 111114846598439006) (.w4 35679755976903226 156152227176319274 2466400083183750 215965238790789202)) (.seq (.w4 190033597340655014 91798839019897850 91871160911727058 249460013562922785) (.w4 113225880010426910 121811098723487458 13863031305077934 6262979299968434))) (.seq (.seq (.w4 633320858256950 43841074135498762 219065921678283146 251435900333267010) (.w4 76777494741847782 156151806155100622 165441962146468186 279861377073616890)) (.seq (.w4 170260666305552478 213716063016261713 56652012552914094 156293746193534694) (.seq (.w4 159956305417408862 274547269730639966 286753721328278285 213716063012849090) (.w4 156431103637394130 166004924993180250 114639061828439218 31176968037146718)))))) (.seq (.seq (.seq (.seq (.w4 214976760568944630 269584155741193338 208650540120609510 267055974907448902) (.w4 285345357546754498 120541708190679110 166145494972832646 159956305417409126)) (.seq (.w4 98027584218013790 56648420915650322 269586157451156358 128570909246427878) (.w4 3702737602680618 2463007237408302 256356816111731366 165723462896524922))) (.seq (.seq (.w4 269587540423677946 128570909246427878 65767969967380266 161079353483791402) (.w4 160234533346808270 83531111937121159 129551862417659990 247913185401179874)) (.seq (.w4 235527766726214578 190488197161616990 160797465974871458 165723441417882870) (.seq (.w4 45391338506097262 215961725529035638 256354063185157542 253684517774496202) (.w4 135184724974049854 162765536140891555 110555608712680142 58337688286726738))))) (.seq (.seq (.seq (.w4 219203901658433142 112945057860884890 160092992667454190 160515995438485974) (.w4 116746709576782338 105667566668157270 58479349335398937 98448972017895042)) (.seq (.w4 182750620271711910 113930220346608302 1619209294512222 160234516256591018) (.w4 215969379059438194 114639224956853670 236376353529863662 274512596547472966))) (.seq (.seq (.w4 13723397804561827 493919104860170 56652012396810634 269591036441597346) (.w4 156437460091998950 267055975016632926 128570063027507650 281517904055176378)) (.seq (.w4 272226682744015766 119841499707016870 269584044260394330 187117012829278950) (.seq (.w4 118432325377131694 156297130670494154 166004924993179998 114634607843938946) (.w4 161082952571492926 132507336740244142 187150440601033770 0))))))))
def a6 : List (Nat × Nat) := [(387,5111481694673337662977392276422685),(335,111230030413720546989121584),(320,62568368304686416095944720),(654,945824578021038818607917096991),(1761,70729798322843610917347475),(1802,72543186998215211452276782),(1209,4766911013347134681190204670369868),(1329,4868335440462447555499867173888046)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 272227198258323217 23858661497702054 190495299932622038 100701330193317934) (.w4 58338611742841886 65937517081593474 215969379059438194 132507281045659046)) (.seq (.w4 274552196043313494 235531297081196653 65235483125681314 213718253650777442) (.w4 160656737323910410 215966733359321714 291541772463578534 132507336740244658))) (.seq (.seq (.w4 65766114676248918 170223983102069802 187114560448956078 160093787225918178) (.w4 128567821077909974 96198989101075642 156154610855513782 98594050724306706)) (.seq (.w4 165159100017876982 156152287131536570 97327731181461266 57354475851155790) (.w4 176415912693140778 211585136919914 286052817017051686 269870831934311810)))) (.seq (.seq (.seq (.w4 54539846310895506 269582712673993658 123644405484822094 132508410562680006) (.w4 160377581485235242 156153313688621514 166004924993311326 159956305417411590)) (.seq (.w4 208647452074385170 12456888216030790 267054274025299062 92256220950667358) (.w4 127867943200425598 116320554298313166 261141937981562850 209074307387427978))) (.seq (.seq (.w4 160096716407377066 279861548872307138 291541643701853678 252417575390350906) (.w4 74101700049805287 128004299943385006 155591738083575446 40467613705378250)) (.seq (.w4 104356858353484942 157982845094003942 70667289695638 119280297821406890) (.seq (.w4 216673556011746478 287317311405233218 156434488019587594 128287136380031578) (.w4 267055974788567382 123082675496358338 219906236394442322 64501723523387850)))))) (.seq (.seq (.seq (.seq (.w4 99996264188937862 255093773801425218 32441011239849522 279864198767907278) (.w4 60026929204366930 128290447742930238 113231092967510358 209636393912569398)) (.seq (.w4 220747023458697966 183035599889433526 164312355537486990 48626449527804298) (.w4 283098734194131222 218501562812400814 119282844776990282 287319080739864926))) (.seq (.seq (.w4 123075163583749614 156434488019587594 267055974935630426 219907413204603330) (.w4 128989818880463306 156152158342946910 87051331541573607 129129740283056947)) (.seq (.w4 164318192555591294 156434681290887622 159956305417409118 161082952567558786) (.w4 68753254667329006 156152158453566126 1619209116091319 222260407662084166)))) (.seq (.seq (.seq (.w4 287035888018199198 59885242317868246 23858644499766718 43839738405650546) (.w4 45388860158579082 68753254667329006 128286157063004134 128570909214969402)) (.seq (.w4 156153313688360746 252417742843351390 279861377073616890 220154984648482910) (.w4 14003395187769686 219339377989062098 224266474307650558 212725390113971318))) (.seq (.seq (.w4 291546247816222774 160233189077745738 267055975016631506 101407481965285826) (.w4 183037420864736510 158264139652733466 8092738645462278 47223988106763074)) (.seq (.w4 41170631023593390 45811536382067834 134196873912975758 56648576377356302) (.seq (.w4 160096901209857174 279861265301180938 215961755444781150 135185012766088614) (.w4 160233189077746686 262446598934695122 63127148050843429 228073387074064154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10907325198437786 6122448015399082 279861548777542098 7533069948624990) (.w4 222194191220021242 56224959458509145 920284841181434 160090089201537866)) (.seq (.w4 7533069948621322 51721388870569222 122518544411329654 58478348662408662) (.w4 117305235781523594 21463809193087370 222154140402647490 165582703929790918))) (.seq (.seq (.w4 115616944091365450 96198988901977642 218080965272346386 291542472519257858) (.w4 160233189077745878 215969379099413714 271524580238106022 252836682503358206)) (.seq (.w4 21462830117886090 355423592579522 40322516828225550 7536235433886894) (.w4 165582703929659846 159956305417404490 116607720022279466 115623549815296458)))) (.seq (.seq (.seq (.w4 96198988901977642 218080965272346386 156152338707453738 98028936140005470) (.w4 120544594593385938 291546247815958246 135184725057412590 42156844790160674)) (.seq (.w4 156290709746423822 222194358628979038 279860174298488097 46514837472485470) (.w4 115479999124412522 267053509705406250 68753254667296035 96202081523011026))) (.seq (.seq (.w4 46514837472480998 291546247815962022 115479999124412522 208649981789674502) (.w4 219765386136096514 160234533322693642 219805669724328278 96198838648378161)) (.seq (.w4 256078363982405394 58478309843999258 160091991917528706 98448808864715210) (.seq (.w4 57352086850215698 214555157869432270 20478281688882246 35543558105140586) (.w4 187395734590787894 51299607147255474 85498971236008050 58617174637477902)))))) (.seq (.seq (.seq (.seq (.w4 43841056956023014 105346831336020554 160516008323779846 165441691572572634) (.w4 114495012845458022 269587540376092746 116607720238946358 98446575566785746)) (.seq (.w4 267055751675055242 135186365770566826 44233974742585802 44409238175155658) (.w4 48485548649677934 164312389940085238 213153151819520578 161076991298444194))) (.seq (.seq (.w4 165723441418146318 159956305417409134 23014060572352274 219910149088286822) (.w4 252416209535175922 208649981789674786 55663030853275394 39196870164415846)) (.seq (.w4 48520621395739126 58620043836463689 117589644062820178 48906399846044878) (.seq (.w4 165723462896914894 115479990674593786 123784988318960810 52144718066061654) (.w4 43844548923688291 156432598082847862 215966741949518430 23014704811154854))))) (.seq (.seq (.seq (.w4 113794274905921322 170083262607725262 224408770806744702 162345578494759550) (.w4 279860058421268994 159956305417404490 123781277570892430 262412870571596354)) (.seq (.w4 115479999124412522 218080965361867782 130505685602473770 12737208813553962) (.w4 3730048290456014 116607720143393394 23018282477490634 223740963458846234))) (.seq (.seq (.w4 43564813253677449 165723441418142830 115899788073734766 264662265161779662) (.w4 223849729137775530 110974939278283934 73257176358521106 58618957118244814)) (.seq (.w4 121810291245254486 204426920596933794 166985951204147306 242423203619607078) (.seq (.w4 87049140982585578 219768805874667242 162345595672138190 162627126484079058) (.w4 215966733350670962 291546247819500966 218080965323068034 6247))))))))
def a7 : List (Nat × Nat) := [(1518,4198934209827242018181981013540897),(1802,3914869045659460523175500415492125),(1228,36557989137851886885927981898307625036),(169,673473536477332713639640129544),(1482,1080977719887994926),(1549,58336094652636013114286125),(1578,2576175539132138807523710878367775),(1864,72543186998199816947638345),(2026,512569140833625106712330657865),(1514,9756470431345964131693266060517440),(344,326709954698558640962062365756756083466251),(214,699660427975716395079752683330659504373771),(1561,12053304382685905453914078961278149000551391043318538171547665)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116607720238946405 256354037501463762 208647451952094498 30191771254560871) (.w4 124482422266987734 219765086381741746 262412870571590286 267055974935630174)) (.seq (.w4 135187254850687426 115479999124412522 120092271214532394 68752374153551314) (.w4 160233189077753618 269554182472797394 268605508903182250 160233189077745738))) (.seq (.seq (.w4 267055975016631506 219766353457648066 285243830034570530 8093691923470757) (.w4 117309517846217950 267895817036044826 165441691566935494 267055974783983378)) (.seq (.w4 156152325846667714 35966436353185894 219906451136912502 252416209535175922) (.w4 78746508674176810 260859750181313054 269584619628463742 84234356988124082)))) (.seq (.seq (.seq (.w4 40747632635219090 41026685282097058 360491751244330 42152142753038686) (.w4 216110168203265246 160515999693738378 2607137751110154 120126153048133338)) (.seq (.w4 256360003009449254 156434487994032042 165305077342473994 219909375751033438) (.w4 208646850656668914 159956305417411590 84937279946135655 359959287893198))) (.seq (.seq (.w4 252976861639544482 135459912199118906 115478667780752382 17663978785414150) (.w4 165442005096141374 208648207965820922 110696285984459130 133775898490766974)) (.seq (.w4 162627053465312546 118437303193772126 135183247651183734 21464857300213819) (.seq (.w4 1759989551537646 189511216425665682 42152142666800206 164312441452961850) (.w4 218502000867481702 285208186145407998 262409181069119970 160233189077745738)))))) (.seq (.seq (.seq (.seq (.w4 156293746236264970 252417734253285726 291542588607109114 208646850633339522) (.w4 6968204343942435 271556709893086226 21469212397866530 279861548777669058)) (.seq (.w4 12596084697140434 159956305417404630 129832968223367083 22310776955149062) (.w4 223143310287373382 12034247347737678 5137105162797346 33147168429248974))) (.seq (.seq (.w4 132786204665250782 159956305417404630 60033435934459034 131765631458152154) (.w4 129838276802972054 133779879832657318 21462950265426262 10031509333541590)) (.seq (.w4 4574185275981834 16079540545199686 129834217826485066 156574181688022302) (.w4 33148744567296626 17662784581075018 41452071799691258 15132799995416330)))) (.seq (.seq (.seq (.w4 81140476000960994 160515995438483706 80891369021313498 38494771929751093) (.w4 130817962993059598 127302476339420282 16960969986213606 5136933622976910)) (.seq (.w4 115483649973096906 52145389083231198 215961755586596622 135463326528770498) (.w4 267053436467617886 133774648492233226 114215014374936918 492759650730466))) (.seq (.seq (.w4 38492882070077442 256498064774991074 115618228361827254 165300949783748522) (.w4 34836194230080098 266772047444115958 33148559939141706 12604902358715574)) (.seq (.w4 285244663312617150 285212747163572341 39203531743759086 279859431356040346) (.seq (.w4 291541841064955058 12602372499246262 215961905906388670 135183131574473154) (.w4 101403282511961510 58199837179184766 163047509229767506 166708320347689442))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221001746066379210 279435968939754266 217231927544322114 11894025195946306) (.w4 353022704157282 40322516627030030 17671258740037874 156293943802532414)) (.seq (.w4 165582703938048350 115479234666896390 33148443898483170 34836022595358474) (.w4 132786204857139274 267055974788570402 62698707020517826 201468096236291702))) (.seq (.seq (.w4 105349704718945826 155022397110946870 276480138174074638 157984425827573814) (.w4 7538159487486574 156430781313778022 159956305417409118 133773918486204162)) (.seq (.w4 114352875303932246 132794717414163374 180215523409501474 50742601259745902) (.w4 38915622826087482 351845868832266 43559594861858062 34974999079093470)))) (.seq (.seq (.seq (.w4 135605391332417358 125898292860620038 156297130549911466 279861544482574686) (.w4 291541841228402434 133775898516197054 100671193482989910 75486455991594)) (.seq (.w4 17100667880150158 269586500940005998 235109969553067270 79167734217771838) (.w4 58196731753334530 65800833966868098 281406620219672394 98031836165506974))) (.seq (.seq (.w4 160092559024393670 156434616866378198 267055975016632926 208646850633339330) (.w4 262409099611672330 156152325786243554 33707784992956178 39055278193187414)) (.seq (.w4 15552134761224238 70383787376806 155027070038376566 34832925897070002) (.seq (.w4 165300949789248694 262722400132076134 58479160221045661 117306120544784142) (.w4 182050793973812898 156434616866771398 133775898379358814 125891755676733782)))))) (.seq (.seq (.seq (.seq (.w4 160234408839814442 159954746414665482 114076210545499558 132792187678166358) (.w4 235073643880193314 277894397821915878 215966441296566142 114070670072156610)) (.seq (.w4 160237780338808674 279858568008108770 235105317992305607 157981384873546654) (.w4 3729545629473006 262690363926713286 114076210626104774 133775035133398358))) (.seq (.seq (.w4 160234533346807562 156434483718984146 159956305417409118 208647452074385170) (.w4 117309516697410850 165441691458405210 123499880030045019 160238106776378274)) (.seq (.w4 269588472428171906 48206174147906830 102251839200891502 116744592161709570) (.w4 181348098654671378 22870763128292710 267054265585700610 133810301013530410)))) (.seq (.seq (.seq (.w4 240172206896258557 166568871476661978 162204845236620122 269590697131183350) (.w4 253401436397837450 71852700273930 159954746269041498 57637058960104870)) (.seq (.w4 162769272698110602 93945630181723867 160237505538755942 248896982018068159) (.w4 131491595468083658 248899683595258270 187395464101958558 186692330863662514))) (.seq (.seq (.w4 58478434405386106 166145503563288282 263398750153806166 181348098754680102) (.w4 253401436393113190 135179278835844454 22877991707154426 65622937580146442)) (.seq (.w4 176697911705013334 123782119365347742 114076210611950798 134337946522421746) (.seq (.w4 160374450500342242 162627066354012630 165441691563266674 190496228675490406) (.w4 57637535786278382 30188193444991890 267054265585700610 190529742276199050))))))))
def a8 : List (Nat × Nat) := [(1864,1080977722975608905),(65,25257198082355830532933592371335217177),(574,11318215977777691494414169358360630),(1866,261357629295090332959190630163120474144779),(1265,3033183134864667968169658271010232719936552977),(962,1080977719888314441),(214,85407766817005189611468386442171138059),(1353,594273786634874302320607764510)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109994823498403233 270291360965266030 126456466662298082 176281437363180838) (.w4 30188193444992034 57639846484581870 156434483724620234 159956305417409118)) (.seq (.w4 262408571185074818 181381805533102730 67914554965564425 210621878449542086) (.w4 160233111794163414 135186898253585830 156152338707715882 247671692326931974))) (.seq (.seq (.w4 186971091210536301 284363675319210378 161081612529901394 160235164682882566) (.w4 165441691563269542 208647452074385170 118574406083645194 117447214341360446)) (.seq (.w4 68617778444175178 96201776469319102 291545414538562914 165718506618428582) (.w4 48630508240048754 22870905101287426 267055974950436938 135466199956918722)))) (.seq (.seq (.seq (.w4 58619772249546514 104359040437127530 116320537102982638 124490926559399598) (.w4 93945488407337854 162627074944339206 9786342983536990 257479250016016350)) (.seq (.w4 258051082159460834 166145662330937190 71852829512138 2604341499206786) (.w4 159956305417409570 247666929233628930 271840263421627945 116327834180322338))) (.seq (.seq (.w4 58203127021117098 58479538366515022 235106950180312458 160092571874300478) (.w4 165441691563659790 166712452242281070 161074560095165730 165718506618428582)) (.seq (.w4 48630508240048754 22870905101287426 267055974950436938 135466199956918722) (.seq (.w4 114350221010705279 271561803748908715 84798088496351402 58197560850188022) (.w4 89160353581174194 71854732182756534 124626814828350518 279861402744326290)))))) (.seq (.seq (.seq (.seq (.w4 257065249736163978 156434732830234618 160237780344443362 270007754478424670) (.w4 270430075431885482 93950702422394542 269587673428462858 263395589139531098)) (.seq (.w4 96201630339505290 282817688954409442 70482576213350 114491009783897218) (.w4 162627057636152354 165441691563266674 267055974936154726 135183445214695874))) (.seq (.seq (.w4 22909160380241706 270430582316010829 219906459558417126 252419052761846218) (.w4 93950814110943918 156156251318062774 157979168561496178 135183406548061446)) (.seq (.w4 92819480095854942 68612529964518190 119841589968707006 135184849646458970) (.w4 2612540683390730 252416209535178858 159956305417410346 22873885660744366)))) (.seq (.seq (.seq (.w4 212768438709067042 35536458520533025 119841521247388302 65802951336860290) (.w4 204426216429389438 98030152733623982 160656728632266170 165723441418146318)) (.seq (.w4 159956305417409134 135463958013353746 208646850656671850 161082952571493382) (.w4 156156251318062774 253397849976510367 284220707663086426 44409148181778746))) (.seq (.seq (.w4 267055974798004746 82967211665887682 130397292396219390 12174744313470130) (.w4 44826253693878286 10873340146029010 242983284491354450 284225918418486390)) (.seq (.w4 160092502972761550 212724943432256694 210339879478433898 156434732697716006) (.seq (.w4 156152287191962242 215966724764537358 135467982436766146 262405745094758146) (.w4 86350743987920990 252975775027498590 44266675325703118 118577366262684410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70667289695702 222298575963231922 115616536144322086 133351267831847970) (.w4 210333952402458234 17665666587888470 164315993416336678 156433281133777410)) (.seq (.w4 166708621025153630 2612540683390730 114357749920764386 159956305417404630) (.w4 119842015309792938 219906451069410770 208651029618168266 282992670221075082))) (.seq (.seq (.w4 46550343793711273 252836811491184001 89160353648019062 109994591350494814) (.w4 254102873230213130 93945458293543306 166708603836632326 279859431354728522)) (.seq (.w4 133353651648135382 267058281303049514 212732910705772202 115479999220616962) (.w4 115620612073528326 135466199852060182 271943227752652066 155163358045478446)))) (.seq (.seq (.seq (.w4 242987334578799850 121673560911447646 271555481314198886 62981802094428162) (.w4 101967439306102450 282954092596889214 105347024627241498 253401376120442390)) (.seq (.w4 165441691569295814 2608731077939814 114357749920764386 133353651648135382) (.w4 135468729690817834 268601153746705830 160236341504841630 132510712810638546))) (.seq (.seq (.w4 22628316763718282 176803852452175397 78042809220268846 62702264141942366) (.w4 85499800380316310 89158987823255162 270145972063639134 16536665686084662)) (.seq (.w4 43842594610548374 157982845289824258 117586805071741786 160797483207033474) (.seq (.w4 166708603836633614 132507281046700106 215961905922642262 212732910705775042) (.w4 291541772357930702 252416209535178858 267053509664640778 19178419493608738)))))) (.seq (.seq (.seq (.seq (.w4 33572554632003586 22166676296761394 2610135467236846 135460530678992586) (.w4 135184724961860898 267055975016632778 100666615207498178 183741078343455226)) (.seq (.w4 92818162483268422 118577379205909474 78890150621550722 121671430597444350) (.w4 12319892498088190 43840992588139706 216107428001422582 233841326343655818))) (.seq (.seq (.w4 162627057763942934 166711258134810974 7529977615551154 291541772345868338) (.w4 72015882027286 119846176984733758 156152287167847718 159954746145578770)) (.seq (.w4 208686737992523174 192039921566027461 135181297705487150 262449128559419154) (.w4 238201817746575045 93100711242438350 101263721744893570 135499082249605638)))) (.seq (.seq (.seq (.w4 107318135446113989 63262598434594678 167691721763003606 291541772404330954) (.w4 123638113303334070 132508470714244570 267055975042191702 43839738412208578)) (.seq (.w4 58761176485364363 271559381194313002 262410907672186566 217514596595204746) (.w4 121667599540230322 104782558342873098 276486756636755098 45251923808293438))) (.seq (.seq (.w4 162627057763945738 166711258134810974 33565944809851570 72016135655114) (.w4 119846176984733758 156152287167847718 159954746145578770 53378827562327462)) (.seq (.w4 1337828832778278 43840992490881278 165441803234121726 53973125291515998) (.seq (.w4 19210720863524354 2610307176399270 156437868156360698 250591023326397370) (.w4 192039921475849926 271558101385939758 262442153502905446 0))))))))
def a9 : List (Nat × Nat) := [(1962,2981823731205172049365070638211101),(1800,39879375457032417816000506546339725323),(330,314474553116716142685086564383),(554,990420041180282293128086560908),(960,131955288072265),(1482,4198934208920215278767327792193567),(962,281785704852558444136641909314234115006495),(162,1739658232288638013117517007384313117618200605),(1864,20593764592709938533743488818354626706485641917820850318949917663992107287297674216514422823067732984830210736140)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117311871341501729 285911920863019658 126878979842970902 53979194180960874) (.w4 70667258233378 123637937238513726 2611655907679706 156434608276308454)) (.seq (.w4 159956305417411590 132935098419972786 132509261148131018 24529875959746902) (.w4 25270571992683982 33565944663310882 267055974797739270 215829379100283330))) (.seq (.seq (.w4 254952520863121710 156293939395500094 267055974788566194 196223568514453954) (.w4 70955030088918 133212089341116718 267055974783197278 114919161132847554)) (.seq (.w4 278030917664971006 259737702866948422 70159950873828382 162486320350955126) (.w4 165300954075041014 279859435654943326 1762429242511042 41452071799691258)))) (.seq (.seq (.seq (.w4 93945449877016266 77759324330069686 118577601606291202 93101123546586102) (.w4 58337482126329218 63263414547582586 183735365957912314 41026543607029530)) (.seq (.w4 72230684921218 287887322092863498 260858272589483194 157984425754173106) (.w4 114349263007056490 156434681290887686 159956305417409118 279859435609330306))) (.seq (.seq (.w4 161082952571489986 105204766646931126 107277815270936122 133069311948949126) (.w4 130395862174864198 71995967871846494 259737702943755926 103377837846760174)) (.seq (.w4 160656737143425686 133210972787380570 114634594931122270 23295926343501286) (.seq (.w4 278589860350335454 159954746144653382 268882628821848690 104083913201487290) (.w4 166708569418698498 132509235258266082 43839738412208470 132931606734377354)))))) (.seq (.seq (.seq (.seq (.w4 99860859840205150 130395479914126382 265504825901125270 197810158635261526) (.w4 58196907891821514 117731807568792442 105210169694423730 12740455802146362)) (.seq (.w4 23295926343501286 278589860350335454 159954746144653382 268882628821848690) (.w4 104083913201487290 156434732768759554 162627083539910338 132509394169830822))) (.seq (.seq (.w4 109566618345771350 69883462340249714 131382424776804350 265504825901123110) (.w4 259739373642253486 106611720662486314 156293887968217914 133210972868514394)) (.seq (.w4 53131900196298846 232991622907497686 2471407934046314 166145486434926638) (.w4 123646089166787174 104081967821685354 162627083539911230 55947917010866634)))) (.seq (.seq (.seq (.w4 43839738404472118 156433775152271754 165441957825153966 103376802776419602) (.w4 130395415487355951 259739373547226106 238204235728360626 160797479007357898)) (.seq (.w4 133216573360508178 104079283304472670 166707611699188286 160237780344443362) (.w4 156152287167844958 130395415487349755 42159216527215854 133072984166045762))) (.seq (.seq (.w4 100703533511543942 35820957163653958 253821836293508098 353551066665630) (.w4 162345514119922910 162627074944209354 165441962146468186 96338403674627078)) (.seq (.w4 128144693907099338 12740455802145506 23295926343501286 278589860350335454) (.seq (.w4 215961725397172294 165723462896262566 21747715330084174 279861260984192770) (.w4 133074951261031959 106193704380468522 106896171928064510 247910870405154638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117306077392345626 53979937210306070 70482574639650 53128451505720506) (.w4 268881963059183686 128144693655834042 160656728632268586 165723166549283274)) (.seq (.w4 117731790488279034 132935098419972786 132509261148131018 228177021609906518) (.w4 45252868701750830 260579013897686402 68046629338160818 119844493401857678))) (.seq (.seq (.w4 61159267192999354 125467765165858418 160660070161782890 162486328865657350) (.w4 156434788669657614 267055975016632934 132930683328336322 291541772460035766)) (.seq (.w4 246501713049589547 116463984643479570 259733111498804934 130400552303792898) (.w4 248759976997621178 77059347686426314 125467765338344366 162345595672139882)))) (.seq (.seq (.seq (.w4 162627126483816906 159956305417411590 132935098383797522 208646515771510474) (.w4 106894887795494658 71573466407077754 279020022918745322 165582545120335670)) (.seq (.w4 132931439230654458 51272292280241866 283663024358621186 131382158499450090) (.w4 238763238672238390 100284121369872046 215966578735779002 133212089473899942))) (.seq (.seq (.w4 85359294653992142 199917896517093242 162627143609157238 272964015938540162) (.w4 133072868070465630 197814466343541362 106896489792211086 132509261095569022)) (.seq (.w4 96338403668463958 283696482233159426 156151234830999361 288027929768468242) (.seq (.w4 119846627962588602 279859435771207246 85361412197911450 58476720723528778) (.w4 156152287191964186 177091602452517322 70725941644036110 167412759464448710)))))) (.seq (.seq (.seq (.seq (.w4 60026443659416226 123646080576850106 279859435609329274 208646515607408322) (.w4 94788620474453762 58198084681665502 162627255335193426 161081230220001554)) (.seq (.w4 160093782969880246 177088462946504250 160094405663459342 78605076367086026) (.w4 32447018874406570 160234516140197890 60028311980412618 167269565231958019))) (.seq (.seq (.w4 96338403689958338 169066498933722010 167834563899099938 208226703987508978) (.w4 60030051441254062 123646080576850106 96338403790884086 208646515623796498)) (.seq (.w4 94788620474453762 58197071069383646 162627255335193426 161081230220001554) (.w4 160093782969880246 215970332507177462 117310213578628518 118577276150515715)))) (.seq (.seq (.seq (.w4 175010595184384626 129408122693682610 116322194891020306 64954360341271186) (.w4 238763238608013950 114357414915016366 128147000139778050 94789960443961214)) (.seq (.w4 117311871341496142 160234533346808270 267055974935892594 279859435609330114) (.w4 161082952571489986 132508470796946330 98031654911578454 94786992862596538))) (.seq (.seq (.w4 208651867155139250 161079142964464238 156152287191175694 157979168561496178) (.w4 132931606734380926 211180609564414302 125473993046040206 123646076208879722)) (.seq (.w4 252415569679813794 279859435648653306 208646515771510474 164313884746780418) (.seq (.w4 160234593477268098 4011325653716662 283661228921782282 156433775057640870) (.w4 61156036305587370 170888686 0 0))))))))
def a10 : List (Nat × Nat) := [(174,5753831844434313112273689412590120709786951709),(75,699660093904147813333052390143467245002781),(254,45860145052275419167713285048137568915587976249375),(1482,7637816832212075094080),(926,584370570249263731397390131273),(1283,71122338677741983471903819236985954449),(1301,675196651469534730842023407371884008972364),(2015,7637816818465495392320),(68,165630475104022660148363281),(1518,1138971334700445475975016742929),(1303,5151796127062619026967156820039763743180587038)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252417725680261225 93946398890860306 132931331871937086 267054347138962050) (.w4 156152287196025290 35961239594767455 8092480775718062 259737702867340470)) (.seq (.w4 238201641676246726 107315249105144782 95071061804254842 215966720465898742) (.w4 279859435609330114 208646515771510474 166708569428793342 162626933184205282))) (.seq (.seq (.w4 353551096287690 267058040807949534 81421410993508958 9642302612245358) (.w4 100277326813757715 283944593760127758 160654834517482958 162486328865657350)) (.seq (.w4 117735449786782222 132508470796946330 43839738363842902 165445067526312330) (.w4 287852014374686402 175013777763013350 213710170380503182 252417742844010374)))) (.seq (.seq (.seq (.w4 135181297619376122 166708569525526290 162626933184205282 43839738363843018) (.w4 165445067526312330 192009784804708034 187253017266817862 133074564577430498)) (.seq (.w4 114631060257443202 42151975396777846 117731953593882690 55946340758522546) (.w4 78606708388069386 164314215520601770 162627083539911006 268882744638902878))) (.seq (.seq (.w4 283663002963087106 219906236125351618 208651991694909006 160238527662722742) (.w4 159956305417411590 112809233904080319 254105544759905998 272964131998731834)) (.seq (.w4 104787725288676826 208646515764171326 132930601587380706 156153206314176966) (.seq (.w4 215969379059175774 166712452130610598 279860621000379666 160233300780814019) (.w4 124202931758337719 39336160433739954 133911834185236482 160088972705601406)))))) (.seq (.seq (.seq (.seq (.w4 159956305417408854 278561132508159762 232994839723312686 132504394875732038) (.w4 78463561633308470 166146358287207638 159956305417409126 279860621000379666)) (.seq (.w4 213010102611840706 269591238386322158 156153128928610462 114498487445424818) (.w4 267055974904954950 213010102613283266 82550612739854790 204991863504833906))) (.seq (.seq (.w4 100563723708467746 162627117895584494 166711258126159094 135182414267484850) (.w4 107455904976543506 106610423502146562 107032648842676958 17243896633003035)) (.seq (.w4 83953951329030966 246223979121020166 124626986812640814 232991622890852074) (.w4 12737122800828522 1620102725700794 166145567987405254 117735806188327254)))) (.seq (.seq (.seq (.w4 279860621016238770 65657291809688758 132504420547888762 213151807593191418) (.w4 184545359255639934 259314876266912050 160234516142952022 252417450782953994)) (.seq (.w4 58199008303062802 110552456146652118 100951878173263482 86770496478057338) (.w4 80296017947985834 160234511936198198 166711258089460226 132930017437486354))) (.seq (.seq (.w4 279859500175265538 25685568758384875 227926877209560042 4019211183261930) (.w4 43839974583632754 233133958152656894 164175247405422454 202034907459947810)) (.seq (.w4 98452661516437982 160655169660853450 162627126485389786 165441691563265270) (.seq (.w4 135181817251176542 69596953693593362 106751165284419958 92818523272710730) (.w4 106610423502146542 107032648842676958 267055974904954950 132933015433449922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 199220363821222939 94228698552801190 58197861374690938 203862054244027350) (.w4 269590572513562346 115483306385153134 160234533396220954 113366986920758518)) (.seq (.w4 65657532534296322 92818261307885178 132504420645538798 159956305417408194) (.w4 220887494444881835 130964425597583470 80297851908984266 156152330141638126))) (.seq (.seq (.w4 75654940742061734 88879248042952862 207380478515449538 202880732591099066) (.w4 202028907390636602 223990213273389534 133916885106887406 2469410922893758)) (.seq (.w4 160515995438616246 162627126485389786 159956305417408854 132935098419972786) (.w4 58337812853755062 70441447322880986 58198359591553614 58620262810061782)))) (.seq (.seq (.seq (.w4 249850732201577442 493236215547214 249739663104738166 113931023371797490) (.w4 198654892769738966 98454057383693770 133916885018287578 256358151993758142)) (.seq (.w4 213150407249561798 58196736052890726 107456325896571470 165160332554344318) (.w4 159956305417408854 279860621000379666 68754241472138946 268605508903706094))) (.seq (.seq (.w4 169240770618523722 211602024328007402 267055974926979530 279860621000380866) (.w4 182754102415953602 156153133275615946 24846546871687083 80297851827199746)) (.seq (.w4 165723445722160622 70441941222623294 58620262810061926 102111101735996386) (.seq (.w4 58197861374690938 165161505037421526 88879247989344358 25403239125945262) (.w4 117309517685784586 156152076738566682 267054269779084926 98452910525846110)))))) (.seq (.seq (.seq (.seq (.w4 174447396110403462 135181297580051606 160236341528432322 156434621272759302) (.w4 30329716900659923 25404102359194382 8233153835107334 157984425717859550)) (.seq (.w4 235105554361422394 125612054650362998 202035702028897570 111681701829609950) (.w4 92818149593778054 174447396123249630 211605524736183214 160515995439141318))) (.seq (.seq (.w4 252417734245028182 117731790488279034 135182414267484850 243690784878993170) (.w4 235242950187879662 98031372513383222 23295127465561562 113933136482471098)) (.seq (.w4 116746786885932558 211605481833304690 77619935469965658 97886202445105738) (.w4 216105679746829126 43839738363839346 161081230274793866 113369370581730942)))) (.seq (.seq (.seq (.w4 279860621000379666 182751474926686662 132934260924684394 215961725379613022) (.w4 124728701209353638 75228008080279490 30332482858981330 8234128779844366)) (.seq (.w4 3312448623414762 218499832103113178 115480153780197246 92818707957353390) (.w4 352790962441198 43558254808859870 15693572129358562 117309517685653510))) (.seq (.seq (.w4 106891907114801690 96338403624948574 267054269940174594 219907902687613534) (.w4 156433775138640330 7810984471986271 118995657632718442 67769982074552414)) (.seq (.w4 102111101658270286 10069325439108730 157979168561496466 58481342220668166) (.seq (.w4 117730368767855582 160097433672551090 182751474926689702 132934260924684394) (.w4 232009109462159710 235107551563683442 170235398 0))))))))
def a11 : List (Nat × Nat) := [(944,932350685847560256),(941,7121105320770403901456),(1580,5542059167538464720877588511042125613337264142),(1503,71334260971408059907252288),(1298,4556175281081491301773215100362083853435936731616669324812079462877673711510650905616150851747870)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160656728632923209 291542670114099674 156295438505413926 165445067416080734) (.w4 85219665297475198 106751165284420478 252417575390352222 96338867485478038)) (.seq (.w4 290522938686902018 105206849677625238 252417450780727402 132935098419972786) (.w4 181623350323745867 280565721600692962 160092391319078830 162204845298749958))) (.seq (.seq (.w4 114498487428256266 51269174007893726 92118658332296750 99437956987684422) (.w4 75086991423638786 65093345588874878 280566417262447058 160373849054190878)) (.seq (.w4 215966638865191430 218498565041885634 267054428739015002 105205359313621598) (.w4 92677639784958614 58620511927077454 163612310452898786 181624600059777838)))) (.seq (.seq (.seq (.w4 74240869882598014 35682277009458810 85084038936727194 113366415716714102) (.w4 117731859219679922 132931464860471042 182754086258151894 130534804401719923)) (.seq (.w4 283096157400400742 217375959457924250 123783905995983654 219059762727552746) (.w4 131520271649671794 160656737323915714 252417592514646534 166712452130609146))) (.seq (.seq (.w4 156434488065202242 133916769152864858 75789278618521942 77622362026740082) (.w4 63404057514150110 101545085098199630 163614711214048898 116744587866739754)) (.seq (.w4 58337954574832130 117730368767855578 132932135027280562 191198089614823170) (.seq (.w4 175858675239290674 75367061980520378 226663972198750454 240874073354733290) (.w4 159953109909706834 115480196735766986 75789360190262190 77622362026740738)))))) (.seq (.seq (.seq (.seq (.w4 63404057509037750 101545085098199630 241860640115854382 93102931792826898) (.w4 113369370581599866 135181297594207506 241897508169260818 12460458398518717)) (.seq (.w4 115341752657976698 92680719344929394 92818639221885526 174447374649198202) (.w4 159953109909702814 116746705281552842 132930017437486354 211602428217855746))) (.seq (.seq (.w4 181661678485574730 160234516085153473 109567395726200038 104784143273232986) (.w4 84766534446682642 72273890987280750 110415940618754126 184719729503177074)) (.seq (.w4 262546306569406662 162345595672136910 162486380405789130 117735806142714382) (.w4 279860621016238770 156434488071621926 2607730350035546 267055974926978622)))) (.seq (.seq (.seq (.w4 255792284637958594 253121657920490278 116746696646794218 113366987046853638) (.w4 97887048540299026 22451504761113414 251434208304763886 213998530164101922)) (.seq (.w4 291542588607109114 156152158317645094 107032648900481566 63404057509038822) (.w4 113789538629257198 250727093292047078 166708517900325618 160238171140592130))) (.seq (.seq (.w4 172372364303075510 87053478990384573 131521439889689834 215966565850616746) (.w4 128286307446234534 181453481145995606 251432782198278062 74240870021532834)) (.seq (.w4 163614981796726394 58200159148115990 269585053560937178 128282300126268482) (.seq (.w4 162204845298881578 215966441256194574 96338403674624450 279860621034458262) (.w4 156434488065202242 182752677612163674 216102660600402987 55662030008451146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 246642678355918954 120263974222106250 267055974783978562 2470908873773506) (.w4 246646376204930366 213431955258281122 163051460622489518 160654108647950710)) (.seq (.w4 215966638865715658 116182316511993254 69033836236573070 262234763657021358) (.w4 128708189160931398 159956305417408970 189784518099503051 77985892204886))) (.seq (.seq (.w4 268605809545907526 156295648906641622 114494995665064286 159956305417404490) (.w4 4714918691773367 123356574100029442 165300949866974570 159956305417404490)) (.seq (.w4 124207213877173175 70165255216631130 210194954397878726 73116503295073986) (.w4 104786234877872506 106755138201259278 69033849186748026 160656728589666210)))) (.seq (.seq (.seq (.w4 162627126484079050 117731996669514338 218498565147265714 165300954075043710) (.w4 161079632591789478 135180752116978730 184757194515221734 210230765779360365)) (.seq (.w4 206253858040649017 105907938642825882 106891898593940718 163046164913523262) (.w4 160234516224219674 166003430341939714 96338403674627078 279860621034458262))) (.seq (.seq (.w4 191194941398159842 235247653339599574 97886022168807478 58619429560060490) (.w4 107456338736253518 104785882703006682 160232257037076934 96342513911796226)) (.seq (.w4 181626644573260950 135182414234979534 240176720938439811 213471735312620214) (.seq (.w4 43421185441599141 80997178896649922 91165497748294894 123500854747532353) (.w4 267055975005621814 55669675022848450 251709373737403242 131945125633268930)))))) (.seq (.seq (.seq (.seq (.w4 132931323166655698 35680858731547854 251711468607734782 165300954075043906) (.w4 251744322036112806 190071095714582185 213430108604275218 42154784035504202)) (.seq (.w4 216109755657027814 252417583924842890 113366986924300282 218498565147266818) (.w4 267054428739015002 213463725156012638 781827977713493 259034513500213918))) (.seq (.seq (.w4 159808743147771874 198936011289991090 91131073581353006 226945369789631690) (.w4 110552125398125070 58338521542364030 223564367242529774 160515999693736866)) (.seq (.w4 252417450782953994 218498564992213086 165300954075043710 182751122739371430) (.seq (.w4 130398920229587126 279860621000381482 191195363356084271 208223272416517134) (.w4 265363603128914810 97606561497942558 187958147721136054 106892353695585518))))) (.seq (.seq (.seq (.w4 58479538201365002 211042626433782298 160234516167198766 116746709576520146) (.w4 96338403674627078 211602428217855126 181626644482821302 135182414234979534)) (.seq (.w4 17670170908005506 156434681290887742 159956305417409118 249637245395997314) (.w4 124204503530148733 175431433354025910 197671491297807614 116746696690045446))) (.seq (.seq (.w4 96342513957409394 115337986182810774 102672123195099318 92818871188784758) (.w4 102106828166597474 160234718031319578 267055974783980046 157844619147841986)) (.seq (.w4 113789581654694838 208226467912289078 90848816940651702 160515986807916962) (.seq (.w4 114634204226195930 105911722609936298 101966086347099286 102530092874008530) (.w4 117591134510846490 96337205399065242 80843690 0))))))))
def a12 : List (Nat × Nat) := [(1298,71334260971407506661703710),(668,688804959135677050316356838538378441023530),(1718,42540184510210518742452196221419847856),(1290,71334261228124783539462208),(784,2576148302031946866654288969719819),(498,3529525552760984797540729783435295),(1493,113648177290934674961358921),(625,39216972472071413353819200561097547840),(1312,584370267353726033937578926144),(647,4995974030753894612981136551242598087520403520),(32,6862972502577743650847),(523,584370266837158653078555664448),(616,2275389176351894248098716910996607907700914404865046476193430198312976532613933369456315702881125410995036191)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4576109480839585 58479688614352002 160235173297855002 69176600952377798) (.w4 279860552259798946 208188578767770698 186550875958746498 73962491674692406)) (.seq (.w4 167553385184172590 187958147726117082 106892353695585518 235106950071651154) (.w4 160093787315968154 162627117894144458 117731996633074934 181626644418202290))) (.seq (.seq (.w4 184722078855531726 279860552259798954 120266564171238339 70157717504855498) (.w4 110556222926160002 93945531264207742 105908539940214994 73679573468907438)) (.seq (.w4 162486320275592322 165582420462080526 291542588607109114 132935098419972786) (.w4 181627305934654758 103234463206773891 162486320275593522 103514649735139854)))) (.seq (.seq (.seq (.w4 99718571839818822 69178765744739862 165160332554340258 132935098383798614) (.w4 60449618265181090 61857383919192706 175537081940380238 2603873346584930)) (.seq (.w4 166144532866731354 159956305417409126 118714642197941187 190069605359226206) (.w4 160371465589563254 156295648865620434 165445067416080734 353550981467318))) (.seq (.seq (.w4 268464083207816414 40748251142229418 8092416321586318 105909781289436382) (.w4 198654536187972362 160095183222281750 156153283625685450 279859435648653306)) (.seq (.w4 156434488071622338 269587707927401050 93946398890855686 106751165269608118) (.seq (.w4 107455904947832622 167691785294284846 252414581784910950 63404057528306354) (.w4 101545085098199630 79027580882192002 167696523685693159 62140542676437798)))))) (.seq (.seq (.seq (.seq (.w4 252416166509877790 59605154660027058 97886202445104906 205726289980623686) (.w4 205695654004594017 279861445611817006 211602428081021022 135181555340481610)) (.seq (.w4 58337692694678126 240594388206848986 121493886560570714 56506490392221254) (.w4 267057723057309158 279859435609332742 273281143427632390 46936903747568973))) (.seq (.seq (.w4 131946581513542414 73684413981594046 226379400486522058 226942749872558750) (.w4 226663602752785190 162348898416921314 162627126485389770 215969379013825110)) (.seq (.w4 117731996669514178 118439137099057842 156434488065202242 182752677612163674) (.seq (.w4 104782640107822574 103514426456738414 92678893869009990 107455904955828350) (.w4 107032648842676958 135180567398255826 249742698755755714 262268077489622474))))) (.seq (.seq (.seq (.w4 73676150495320758 159956305417408970 33566876782725167 103234501901355054) (.w4 162627126545684794 117312923664326750 252696683848566831 167695054693274938)) (.seq (.w4 71994202687211622 160234511791491530 166711258089460226 211607354390284978) (.w4 93945471252370506 110552456133153834 76493653256504954 97886202445105106))) (.seq (.seq (.w4 115478375572769606 132930683135133854 53135734505707818 88215370676374986) (.w4 166149042630233433 159956305417409126 88172266237002682 114633727437507750)) (.seq (.w4 206116122741639214 267055974926979526 182751754206122434 93945853504462318) (.seq (.w4 58338577345090602 106610423486942170 49189209304176938 169947528766882678) (.w4 260861803160866470 156434488071623254 159847651382334042 159811208560184757))))))) (.seq (.seq (.seq (.seq (.seq (.w4 235386999146220762 103234502032297162 161925406199188262 205694631831211170) (.w4 69174337659541854 77623641929092266 97886022037474514 110552125394585354)) (.seq (.w4 92818162505812862 106752664224728698 267054347140272642 117735806269067862) (.w4 279860552296762034 184723530678471974 93946398890855686 35962067267458090))) (.seq (.seq (.w4 211228900792798 43841061217566730 156434788662974462 267055974935892574) (.w4 109566141769814466 83536218568198370 210195405367871910 19352991802917406)) (.seq (.w4 3870416221437974 120264072908446546 160656737192709578 267055974931304906) (.w4 280948799444554178 267050971345913006 118855800622974407 215966441253437486)))) (.seq (.seq (.seq (.w4 210235163922210214 267055979115781937 234682311155556147 69738571618260538) (.w4 65937529836209798 280986185931100998 210193025957430194 160797470415851982)) (.seq (.w4 182754086267981046 117310333939814882 248334547530224862 115621389444779282) (.w4 96338008463971566 52041743041896210 4440641849984101 17107114597097522))) (.seq (.seq (.w4 165723282478533978 267055974783189206 17104966298210754 355483816624682) (.w4 260865372170682722 1760243224220042 215966724760997042 4476642414108070)) (.seq (.w4 52006000262187465 198095593437593726 104781733873259742 113366986884975878) (.seq (.w4 182756169297759938 87649908268930090 177821896045696905 45247633191144766) (.w4 160238480425682406 1764267484189198 269587540423677946 70448398505199)))))) (.seq (.seq (.seq (.seq (.w4 9079189358185790 167269389089835970 33571644189117386 88178326441230386) (.w4 215966441254225826 96339898316955046 94788547641805974 106895858569779734)) (.seq (.w4 160234546301568638 135186898217406918 105913526411100419 70161209212863090) (.w4 88036403539151486 215966441255144394 218498410357526978 267054428739015002))) (.seq (.seq (.w4 187957808610087518 182747905764428766 184721443319256958 235103759075313338) (.w4 160093782974466490 135183900344392710 55667115338866450 177821896027342126)) (.seq (.w4 45247633191144766 289995348017873250 156434681143301858 159956305417409118) (.seq (.w4 269588236156736130 187962618941215874 87616261298523102 160093782993605090) (.w4 135182414422543634 218924355170899683 160797483262217522 218957228987848698))))) (.seq (.seq (.seq (.w4 232999413911847017 165723462951174214 290029660607289338 35965620430376613) (.w4 160655770820873562 127966659874722250 262553887090346438 35965109366489158)) (.seq (.w4 110268099343750998 110697205214418710 58479031408855070 184726180557822490) (.w4 218500527855833570 160234516214910246 156434488019587594 215969379059176026))) (.seq (.seq (.w4 117735806182956454 132935098419972786 269588880320665471 219902400961650130) (.w4 234966972850310738 160234533258988510 159956305417411590 132930683177344786)) (.seq (.w4 211602960678588134 116467707451252830 83955209807269098 127582272024287270) (.seq (.w4 12738522976163826 266911904521716374 234398533818718686 128988276775523166) (.w4 162503506 0 0 0))))))))
def a13 : List (Nat × Nat) := [(441,5542063251425409400206278597103282353503043657),(1461,5542063251425409400206278597112289552757235776),(1368,56220806658323626045317134),(626,34397932671185172397723481004273033244),(1493,39216445124456356361892303334310903821),(1503,8707795528736267903040),(1335,20218694468107047084096),(1239,148758930993897021123390838359754418072609074029297481351634322419204034032212434817441944357867671235506524102299164316706089161316323855546453359195152392)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 281553572570665821 124484406633108198 166145563692831182 215966733359190362) (.w4 113366986884977090 135181555429084866 351966156363774 235105554299946206)) (.seq (.w4 134198110911923838 267054269828763990 120546432759042654 219872466140338046) (.w4 132934260924683126 90284995169129335 269586196038485674 90573127448074546))) (.seq (.seq (.w4 215259077310090310 107457107535399502 79031678372875226 120545273192318894) (.w4 162486380506061942 215966720465900046 113366986884977090 102251839307189954)) (.seq (.w4 4011965584313250 634553541525514 235105554299946214 134198110911923838) (.w4 267054269828763990 156438615458255454 187996557717212342 187958714847531869)))) (.seq (.seq (.seq (.w4 279861261057855206 124453582761173086 53131900116605450 235103759075315042) (.w4 162064155003002350 135887394486161902 160656728632266470 252417450782953930)) (.seq (.w4 132930683339218706 123467312312291874 106054182375725598 120826344313392598) (.w4 2462955552970406 118861379630072170 116745494031830474 267055975016632942))) (.seq (.seq (.w4 113366986884977090 205972503472313206 92402701771546082 161501213728376450) (.w4 58479688584729078 58198084762671642 135181533845457746 160234718078374434)) (.seq (.w4 68757419646489102 161501213693250406 162627057764471246 211602870464749330) (.seq (.w4 14848790950480743 131520129959002666 235668495516631042 43841056922599470) (.w4 269591525984115078 68752047767623678 104219307883041330 123785306211945734)))))) (.seq (.seq (.seq (.seq (.w4 102672084571724522 160234533346808270 156151806156673498 267055974935630174) (.w4 279860621000380866 211602398044556994 31037715477926774 43839974802784266)) (.seq (.w4 216110640650062194 164034544221753738 192321357789858722 133919118366547110) (.w4 162204862478881238 165441691563265270 117731790488279034 211603798157363890))) (.seq (.seq (.w4 79032640318409898 192357018932153190 104082543188711961 160234516113462618) (.w4 132930683328338950 250551048094028322 19212314392593990 119134286237204902)) (.seq (.w4 7529986311920718 120263815306875454 165441691569295882 267055974783193730) (.w4 104505812144951746 106896408253762406 104082547436100118 204003875045577250)))) (.seq (.seq (.seq (.w4 252415758570425602 113368812287368674 96341268413222594 267163341708398338) (.w4 10907183373290698 39336482331106038 3737495573435746 2463136076988770)) (.seq (.w4 215961729674842566 12491476590206374 252700931577022901 198234746083151322) (.w4 267054334117872162 269591556115074294 218358952917112995 164311548289941506))) (.seq (.seq (.w4 12461978723223710 100703898582458002 165441691569167846 117448893718404102) (.w4 267055974783192242 104505812144951746 269166732327455590 87893170931175106)) (.seq (.w4 58620546277902914 161782671490356774 163047496312754518 211603798177680270) (.seq (.w4 102145195157820034 76448379509837 201190005808106662 105206287162606062) (.w4 162488141310004590 165441691572572686 117448374092894822 215961729718750386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 269583683443301798 205974663685409690 161782508281601506 235103759075314334) (.w4 160236088127982478 114634809816584646 279860552286275498 115196256554358359)) (.seq (.w4 242851261384035950 212306676875546 249744550863110146 268458380391415918) (.w4 160095032662229206 1762394839261278 267055974878879214 110833381368074690))) (.seq (.seq (.w4 160234576333178498 156154700964237806 69035236415050254 201227964642298710) (.w4 71586568412237 164311247451789594 120263815317884206 102108546116949590)) (.seq (.w4 33572176711850518 269590873288540210 104502530909342606 162627126483554758) (.w4 165441691563397462 159956305417411590 132930683222957842 175294999339274786)))) (.seq (.seq (.seq (.w4 219030931547294898 100705865724532462 205969436721352178 178530788936326834) (.w4 98306473500148666 269584580998925122 117307877021913482 133916803489663578)) (.seq (.w4 175291675031707106 132930017544835618 116746696689783238 252417734245028182) (.w4 291542588607109114 132970282792061618 125613768204031081 258047882226505794))) (.seq (.seq (.w4 67343195435636818 41448974879883266 93239923958284510 117309779785095166) (.w4 160515995439141394 156434487976858114 267055974935630426 135181950566076866)) (.seq (.w4 134194206736321714 179831382614151510 115334425648897713 71380315475186) (.seq (.w4 12600091901894206 156434488071621814 165305077243514598 159956305417409118) (.w4 55944836519268874 15836474295124758 40180568198938634 263959720186550322)))))) (.seq (.seq (.seq (.seq (.w4 2607012952868142 38216685738200274 272397410895205806 114491018378412390) (.w4 159954746297356810 33147237013982482 218499007321148710 156293067629206694)) (.seq (.w4 291542472519258462 211639047097094746 22314268672855677 186408703967958982) (.w4 191476804012151910 172760552098960302 70301298259855634 98166311626672954))) (.seq (.seq (.w4 58618957168314998 67631748405331574 68189364017497982 125611217155589826) (.w4 258045799167367038 159953109910231122 162204862479143370 166711258089460238)) (.seq (.w4 114357749957069490 156152338612424414 211639485058850910 94226658455131677) (.w4 106752638409574006 269586492392409842 181770658959002790 277753385520668490)))) (.seq (.seq (.seq (.w4 211602294825752374 134194206779052786 162627117893619422 215966729055702262) (.w4 166712452130610598 132935098419972786 193162209246221303 121390058820804126)) (.seq (.w4 121426149557606394 212323865008485 114350388293337090 28922440881707367) (.w4 71586567586619 38215684880401562 238201817664389946 105206845521988086))) (.seq (.seq (.w4 116609549734579474 115621612783738534 104502655467069522 135186309866528238) (.w4 235103758919207902 209066550674132230 132926968027484770 161082205272086522)) (.seq (.w4 116465157288563702 218503624595508603 162482609487806466 165441962146468186) (.seq (.w4 159954746249649842 113088264012012966 228774681355193618 121254020024567394) (.w4 68050129818291726 160654851644396290 121429808710750674 0))))))))
def a14 : List (Nat × Nat) := [(944,113809319075904),(1277,932357282917326877),(206,9150269688521765101623),(1625,436946986287365483650452116616360828813324),(2019,1228111783495761860115138191529),(862,7528609018684022332786166784348300931046071781059219117579166923512308509921473863692)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188943559446695289 291116227217394854 269585848112583270 106894247964644398) (.w4 117311871341496186 165584035254836914 215965732490382514 179797057212715458)) (.seq (.w4 79414833436627402 38214044274984882 116605916251886834 116466415833483475) (.w4 126177272409557202 197815213680299530 121392476881491014 106891898449103858))) (.seq (.seq (.w4 58479538212767858 113935223941169834 291121260875551258 260579039807607854) (.w4 162204840885690034 215966733359976974 117731996669514178 114357749957069490)) (.seq (.w4 209065949288665570 277750323243720102 182580592106343594 38218455208758170) (.w4 70482596795438 131238676608385846 89726211296005530 105209671417531630)))) (.seq (.seq (.seq (.w4 61159267057865474 291119349516274418 165160341144805078 291542588607109114) (.w4 279860621000379666 13443911376375026 177542795331473090 58619996496398614)) (.seq (.w4 200061636189031550 186551430130503306 237357800726535578 70379510235614) (.w4 22735067934949490 135744509648506442 118573067012215498 160797479005393350))) (.seq (.seq (.w4 267055974935892594 96338403674624450 159671497468739966 126033429718306582) (.w4 135181546839154770 45533612432135158 156434483623560474 113088143644660102)) (.seq (.w4 113930924669212174 51448152847882862 186550974641537134 166145645255003034) (.seq (.w4 117731790440698470 13445917084551858 160234683770279734 132935454902911918) (.w4 279865379851799282 279865324156130487 257338985177587743 165156595956388794)))))) (.seq (.seq (.seq (.seq (.w4 6509597497561694 214698334949283622 130963923108040302 238483185377807554) (.w4 257346398082106382 135746888926431730 52992829229439566 118573067012214026)) (.seq (.w4 17106740938216546 131950223758268258 7249172519391938 47358313017180710) (.w4 5841080380228458 70375187087370 3729661556883570 186555767846804126))) (.seq (.seq (.w4 157841240098800558 166145645293412434 215966737654288730 96338403790885314) (.w4 114352767929749250 132926968027223030 160234683770279734 172194050230100051)) (.seq (.w4 33144741533261050 108018532796240671 58480423146555658 282252587014229166) (.w4 135744312015003634 56789331203135694 165160349734604074 96342513957278298)))) (.seq (.seq (.seq (.w4 114071292953038594 42432530991090870 156860123425603586 135883056635383038) (.w4 132926968075329630 7532945442668614 159956305417412690 282537326346015615)) (.seq (.w4 23579376932684774 175575052681809022 156856077593810190 252417729958187470) (.w4 116605134528127070 165584035347759486 215961905768632778 5840960250518950))) (.seq (.seq (.w4 54113678089323702 3870287381463178 268456885739783254 112806668739780690) (.w4 292109532751535114 279859435609333854 277745551381038594 53136628961316010)) (.seq (.w4 158545631946149634 156295627316985882 2466962655349942 215966729104982230) (.seq (.w4 58479688440287682 189648586768849434 71698190638502 156438602696818794) (.w4 160093782991901154 128986919788384667 106894960796963910 117307885776340606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 53135048463162862 43558555617795798 3729661553082374 114490176807829574) (.w4 160092374087704658 165441691563397578 291542588607109114 279860621000379666)) (.seq (.w4 291156166005821122 1767660399173297 119278962266672038 117731790488279034) (.w4 291120981590216450 9961233909482414 220363212054927477 176139437096763669))) (.seq (.seq (.w4 104925425213869234 135181297580056078 282219637317771026 98449075188208106) (.w4 220330325731509966 58478305548897246 160092472895937050 135181297705488842)) (.seq (.w4 161077545192202002 7532949854032886 2604908526240102 220364603871401978) (.w4 121530852085798225 58625425364163994 252838138482857894 179376674264124630)))) (.seq (.seq (.seq (.w4 11892968468192506 43841061210357766 266212714038627234 155022397263516042) (.w4 2604706703022198 162627057763942682 165582703929791062 96338403674627078)) (.seq (.w4 179797057224642306 215961905768629166 132926942300151206 235105554422600591) (.w4 106893126789961230 269590950549069042 117731949302583750 179797057224641202))) (.seq (.seq (.w4 132926942257815634 289747429565598930 1767660399173297 215967051130806314) (.w4 135181950454406566 132926942182050994 117587526743004047 17381378569732098)) (.seq (.w4 269587673490195546 41452565569538958 165441691569295818 114353334714438274) (.seq (.w4 7530467259257314 12600886686849018 115898186186854082 26112527144130510) (.w4 239611567586083882 226100824687051282 115334425410471174 7532949613776050)))))) (.seq (.seq (.seq (.seq (.w4 239993747943522662 269590950476321862 106898087606158378 10062912980059550) (.w4 15129763200303442 351845868570238 39900300085886990 266490014093608054)) (.seq (.w4 12601380560639966 156294021111943622 165582703938048350 159956305417411590) (.w4 279860621000379666 118580218246664674 132928312298636206 90039554993200535))) (.seq (.seq (.w4 16819304532345937 291398019981837106 106190070761589246 117730171141300110) (.w4 114353265993910962 104928338203184026 160093018551946558 28824885048054218)) (.seq (.w4 243127664086949373 102252960217763078 248757150679631486 119001502943480742) (.seq (.w4 160097120265767834 135183445202768330 33152562814980578 274092818156064450) (.w4 70388108689702 19812291164832306 165155526504945725 248760834663617122))))) (.seq (.seq (.seq (.w4 160234516128668914 291120981609618854 124766985510486311 10352814853656066) (.w4 106890726019765710 17382460862826110 102245839234731270 267055974930780614)) (.seq (.w4 279860621000380866 33149165478415538 96057159492406978 93950878641755970) (.w4 17381606098406306 156434681292722634 159956305417409118 161078180894023442))) (.seq (.seq (.w4 96057159659920898 93950878641755970 278172660332694434 2744383188311890) (.w4 10352453986222130 156434681292722634 159956305417409118 161078180894023442)) (.seq (.w4 132927569487533046 171071165220167507 21182291263298706 175710760654406078) (.seq (.w4 213858737527390430 52711010691128566 162487033350129122 165441962146468438) (.w4 33147803933416454 183627759771782350 0 0))))))))
def a15 : List (Nat × Nat) := [(564,2672911697988199677924153381883383550574883865099331960862),(799,10506872521080346410756524229492780),(2055,62569475172396628964433993),(113,10105235173818430298141642564490024763570530059965328523175295407062515726),(1223,261930326631621141526365553423333977115316146453749771),(2068,932325941869518865),(70,281782713501271580077743431380254534656029),(1347,82417328619893586965356294135077216300),(1565,23386657967010586806061238615701877784375294418973),(2058,2854816646363617304633875537644710521909534749),(1251,348483540483258131694762047162578121252893),(1893,512551609047841255077955493917),(639,1262775918279652360081330593951),(204,410085670265636680071999681342436666089824878640496669),(140,6105314810166053496562112266338315),(19,85405211104628811167449127496250949643),(73,4198822785853424278641619237060637),(726,348483540483258131694762047152679765131293),(2004,281778226930852725103849963795576510464029),(1304,15066313181246114783321780601366476244485440038133243668832267)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159956305387263993 102246912754130770 56795709182379618 155311597694717634) (.w4 43564916447056266 37647864398152886 165300954083299850 267055975016632926)) (.seq (.w4 266490490850316738 64673954757379119 84373913209341594 192044061813836622) (.w4 120404544184715982 13300841805062138 57499396608953530 160515986848941646))) (.seq (.seq (.w4 96342513957801206 132930116392652546 118580218246663346 493116172574103) (.w4 216110550226112174 58483601263759754 189646967463939038 160234516253056514)) (.seq (.w4 267055974935630174 118576249653236162 179796266787343714 291123721714863698) (.w4 284187295000501654 22308676582050782 279437863256005146 7529840029016118)))) (.seq (.seq (.seq (.w4 267055974930780614 132935098383798722 179796266787344866 291546591309925970) (.w4 60871044822638647 162345595640679154 279861458580607442 173987870082670686)) (.seq (.w4 192039375965065722 101966232405739126 160096067898902142 116746709574685122) (.w4 96339898403066482 254282372936699650 104078742305181265 267055974935366918))) (.seq (.seq (.w4 96338403790885314 101859906361560834 128991158695567445 156292457651445518) (.w4 267055974788567390 37648349741126082 179801038669811042 21893451096755906)) (.seq (.w4 161502093204884662 287460256401265782 286336031635738998 254244375214497734) (.seq (.w4 164312802302823390 160234516112677402 156434488013558286 166711258134811226) (.w4 279860621000379666 7533074286972082 267055974783189350 269591195222741442)))))) (.seq (.seq (.seq (.seq (.w4 132928299487535158 291546591380177966 261247071490348022 117732533341327870) (.w4 128987332130544699 59184007262837818 62983288120874522 163049394688428882)) (.seq (.w4 162627057763949082 215966724760997110 96339898316955046 118576249790074626) (.w4 136031636821581582 120542807803889238 266491921293058130 122479907818640026))) (.seq (.seq (.w4 226096710044426178 107454466162628046 75993022006558 43562189128269834) (.w4 157981200341075166 279718865624304526 290138559256003494 156149314977730330)) (.seq (.w4 96338403673444702 118574823860932354 159956305417404630 291119173337547110) (.w4 132932044820521054 235105318018647639 284083548817134982 161077648312046022)))) (.seq (.seq (.seq (.w4 38492620094611339 218354215366755954 128986575947498462 102248789650382730) (.w4 37647662587780106 160233249250676066 267055975016632918 96338403790885314)) (.seq (.w4 132930116392652546 38605390046893046 21891343116468226 257585951033328550) (.w4 43984500233273842 117309517846224282 184439740571785754 34833690407668634))) (.seq (.seq (.w4 104928467080511562 160234516122897134 117731957888979542 161082596091038386) (.w4 267055974788570518 120542807691825602 132932044843851858 69321534635285659)) (.seq (.w4 73121412508224922 58482866833917694 22307104602523306 78595972992214) (.seq (.w4 216244312755871830 115475188755275526 96339580491862470 266491350051524354) (.w4 267055974788566198 259872843854188994 120542807829322906 132932044843851858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 286477404739903575 122520730436437954 204143620356382658 76071530954424978) (.w4 273806568422704894 162627053538841150 156434488013556982 166711258134811226)) (.seq (.w4 114352767929748146 215961905910190562 35114387893198246 37652168195251418) (.w4 61012911813891062 269586337710016674 291546595683009794 282537819236442194))) (.seq (.seq (.w4 6262979303375934 633681658577182 43841074134188042 273808363597666302) (.w4 128987284865745830 257627903124250710 37650772097958246 156434608276573538)) (.seq (.w4 159956305417409118 114353265993916510 37690595298841590 130256413197014617) (.w4 52287531280433178 38210273295800358 26529031637371314 40322113007852358)))) (.seq (.seq (.seq (.w4 87756921646154142 14849452212291962 72153409978646 10632855131067854) (.w4 228772367193015558 7529840284074546 156434496607293894 116604602114052698)) (.seq (.w4 266491921171549362 105205329177281454 215961729675759362 53663150127521190) (.w4 178384794432770474 26952853757594802 290978580777369846 53691667597827698))) (.seq (.seq (.w4 85361412264236578 58479104431557042 179797057073256986 178385000674693578) (.w4 165160495616824330 214977743971352618 156430171610619502 45250622249828882)) (.seq (.w4 53976316702687726 228768871073513750 33143732465896658 291545839683702466) (.seq (.w4 159956305417408966 204852294257514019 44263368274681482 8660937029518814) (.w4 180501272831918298 1477836011144526 85359964702706098 40323075080519694)))))) (.seq (.seq (.seq (.seq (.w4 214983688223004162 274089838443431174 162486320275594930 165441691571655182) (.w4 116604602114052706 266491921171549362 105205329177281454 9781309235203842)) (.seq (.w4 72015882027430 291119018896719950 44727486774319098 141938075663670977) (.w4 142923285391806422 143908465010872298 145315878530387970 141797475679146030))) (.seq (.seq (.w4 141093814006255682 140530898412048474 139967991407644802 139686542200475810) (.w4 139405101583241406 139123656671039710 138701465680417010 138420166797103350)) (.seq (.w4 193303200230342682 146160123086833138 165300653432836442 165442005091029510) (.w4 165726933170589734 153479374417629362 36666241130631694 85362245364686562)))) (.seq (.seq (.seq (.w4 115759249331784778 117311871341496766 160093782991901154 31032661388102834) (.w4 3031364332617738 140249947327758350 137997322992550634 18648539821444938)) (.seq (.w4 14848391469141198 1763992476779438 137152872270860750 136589905137045302) (.w4 156575474591534886 211288971874126 45256016911074418 72015899205014))) (.seq (.seq (.w4 215970560128647246 13308589923045826 228773840474408182 274235827611341266) (.w4 218496546522988838 165300949788331298 44688278129545822 198232285040413050)) (.seq (.w4 70821881120006 291119018896719950 215961729714029038 37648289748819366) (.seq (.w4 117311871341496766 160093782991901154 115338428412398770 26249179116314718) (.w4 266495331267709374 53976883415942062 81756162 0))))))))
def a16 : List (Nat × Nat) := [(2018,348491517758017053509220183214893439262798),(1893,7637614146587128832029),(270,1427402873595799800677991377223012614695665675),(267,7637614143838349762589),(1625,512560072192611781997953802269),(317,512560072192611781997953810461),(623,10445953505952802880133525942935581)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115482090746609741 267054265585705042 100417991185041855 97323213901335530) (.w4 288867145927957414 117734612150589538 291119551520246450 44687651016739758)) (.seq (.w4 156432396372085646 267054347138962050 179796266844099018 98588476953500583) (.w4 162486328867623382 49611520590713358 100423797996192582 44687650885410038))) (.seq (.seq (.w4 228768871073514930 215966741949644850 135186898256731558 33151811299382262) (.w4 228807495838139438 114631068758515705 178632421927357682 119698279872661038)) (.seq (.w4 215965170106564902 116604601991503270 37648289848041554 269590989075320018) (.w4 132932044843850086 260681329820634882 33152219319962758 135181546702308398)))) (.seq (.seq (.seq (.w4 269590989043341410 160238514903914854 55669988749841398 218497568486923850) (.w4 44684468437458986 105208254266023502 156293939507563730 215966724769255774)) (.seq (.w4 291546247819500966 179795699880234258 132927706686234706 5988582433003879) (.w4 351850178085202 40181775084748814 17669115554109814 218503482884431182))) (.seq (.seq (.w4 156434488013558282 2607137644548698 34837409846990842 104926298186358535) (.w4 279442239661476590 38216101477027130 116609549734580678 7532949617968046)) (.seq (.w4 2604805574298522 228773677365396446 215965732726054994 179796266938732994) (.seq (.w4 260719639799700815 43564852066062730 104505640350973954 2604706574441966) (.w4 156434488017361574 132930683328336478 37655410926752758 215961905768634726)))))) (.seq (.seq (.seq (.seq (.w4 214667910547840422 5285655365621106 351863048307794 43841074135503758) (.w4 117308267956606974 106891907183747034 104499983948125454 34833690407673358)) (.seq (.w4 156575345764663370 165441691563397462 279861377073616890 161077613928975634) (.w4 33151811299382262 176176206383744046 121248586921877029 126600270699236318))) (.seq (.seq (.w4 196399167201807574 10626284032688662 1762798475871494 112804299016178894) (.w4 176136907318435370 117731683014611398 114357749957069490 37648289767297506)) (.seq (.w4 215961905875062466 263996399142641062 115334425648897713 38213756664349374) (.w4 25263558307550638 218496022519676930 162484924269141326 165441962146468186)))) (.seq (.seq (.seq (.w4 291542588607109114 114352767795006738 37648289848041554 211853160844824258) (.w4 119278030062421906 160234584886941506 162627126485389778 179797057089904402)) (.seq (.w4 68193778361409618 160516059863647938 60907156861817354 156154838291125305) (.w4 69319330145735006 120407035349634370 58202220741331954 163046164913523678))) (.seq (.seq (.w4 116038830204852762 195274431284317498 160093787155404126 291542670112526794) (.w4 279859435609330306 33152562797546738 37652052136761410 104502707006411354)) (.seq (.w4 34976742667787758 266493415915986494 267054265585700546 284184928369446658) (.seq (.w4 263251256639687646 190635673442389306 157983081420754182 21041583853213578) (.w4 104498338870657466 160092369815674350 159954746297356746 161082596091038386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 218503083463349238 165297329122775386 272398476165193126 38108731781881166) (.w4 119143176643354533 58196981060143586 58479538195859322 235106950268259650)) (.seq (.w4 117305235791610118 172055232391349402 43566320942256522 215966565850612846) (.w4 114354296948986306 156295648786190818 267054428628390238 228777100263363166))) (.seq (.seq (.w4 211882365446196930 160656797351871546 60873926640210442 279860621078109518) (.w4 109567395661586514 104501165223778842 119142510926171486 38638399993355734)) (.seq (.w4 68050198447718402 98588468201723782 160234584886940102 291542670114099666) (.w4 279860621000379666 291120981633731826 156295648786193814 267054428628390238)))) (.seq (.seq (.seq (.w4 263961472352195166 79412290790693222 79731070773302846 101967572395302798) (.w4 117311871438882430 124772010460384154 160090072154576022 166712452133097930)) (.seq (.w4 279860621000379666 266491921171549426 156434488071619502 165445067416077358) (.w4 228776842786440162 120934647245639362 125051613060727046 58203384771446710))) (.seq (.seq (.w4 60026808732420126 269584443598506170 117312202218476058 172055404190041242) (.w4 43566320942256522 219626809845679214 160095560973485114 156292543645422026)) (.seq (.w4 215966724769255774 96339898316955046 179797057224642306 132927706686234706) (.seq (.w4 38111656687377982 171071238203972685 39900372921948126 165300954083299850) (.w4 267055975016632926 28788943758004674 119001502936402854 96343038040804250)))))) (.seq (.seq (.seq (.seq (.w4 33152562908172034 38077545935078446 58199837179184766 179797057115851602) (.w4 28820963724694146 117305574907124329 132931439230654458 70955220278846)) (.seq (.w4 37655333381676110 119699967844451123 269590907540151538 104078570329407538) (.w4 28785831000480510 160237685957395514 215966724760998414 135183445103025574))) (.seq (.seq (.w4 291120981633731762 228772843953259438 119699967844457807 218503199267167474) (.w4 165300949885584078 266495318450315358 12604318343431086 37654259728194894)) (.seq (.w4 93946398890855310 162627083539911230 43558254960906698 156434767289717130) (.seq (.w4 160654851779494971 162627126483816966 98454108875424563 219629666196458970) (.w4 217515769101222706 277605518472715742 17106277075196406 38073010327454318))))) (.seq (.seq (.seq (.w4 54395346357649878 41447201058127910 216103751292485854 156575345764667786) (.w4 165441962146468186 96339692258269178 179795631295500034 37648289848041554)) (.seq (.w4 263953544063683770 200446530865532610 200205917037332766 160234524715189510) (.w4 126176224378950106 60026442736569818 1766057342634170 241720456700173806))) (.seq (.seq (.w4 215967283077251706 135181297619377574 37648289848041234 62987007762042042) (.w4 69458836247611006 291115879267109082 200343871516254226 101966086382624862)) (.seq (.w4 161075217320579610 162627057770107894 218355911860721891 17662608496072138) (.seq (.w4 78603719306942535 167836127346494362 267055974890278054 279860621000380866) (.w4 228777100337546286 257001214 0 0))))))))
def a17 : List (Nat × Nat) := [(713,4888617850067206111640179264610334),(1625,7637740257272299855901),(1985,130215686840249033767346398122173964906014309368455194),(1935,62568331294063991200137245),(432,596755108650781987252861018142),(179,47136237872061977496275557787659248241081856573469),(1811,1272646793058384279423760449565),(1875,7637614138338039824413),(204,4888617850067206044085634292891678),(270,7637614138340254752797),(583,8113560591431310287113046090432528),(1592,614080827226546907920175013917),(1553,170160127129807753266119349210313922822155),(1960,1846978501366322172709660477211000185692274974003114625211948767354896)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160096067801521825 117309672358741622 162627255333356602 160238514644129890) (.w4 132934613231801334 249459734404570787 124766753417665238 288872115303815394)) (.seq (.w4 96339709338785890 266495318601305858 272400906997662638 228772844164022630) (.w4 160096067801515774 163047492017653534 179797056999460102 64146073301881474))) (.seq (.seq (.w4 50878322342692385 53972850657133634 21604469366392198 171911462844301314) (.w4 156295648786189554 209950197142065502 119418286522308161 51025369016377434)) (.seq (.w4 166004929283822030 263256216218209630 70843357660714 37371904236520882) (.w4 218496374648802518 104503858008624486 218639362691112430 116463748546368850)))) (.seq (.seq (.seq (.w4 60874356107316526 79731070715497202 101967404900091510 17669729683310206) (.w4 13308005594238214 228776842639507814 160656728731092014 116746709574947274)) (.seq (.w4 165441962146468186 215969379059700322 166712452130610598 132935098419972786) (.w4 291120981633731762 37684320197844375 74395304662181 117031998502805166))) (.seq (.seq (.w4 74240960257394858 20056872441022078 55242722012236766 223424214035008806) (.w4 51441255191485038 112519628393481402 156434483681890902 267055975016632922)) (.seq (.w4 116603949117149634 159530760002669746 291541853949858234 279857644530762086) (.seq (.w4 104498265974836438 21892906505015042 291123627295575746 47083434248999926) (.w4 5418876505490766 78039888742121486 63408979669615090 107461209261280934)))))) (.seq (.seq (.seq (.seq (.w4 56792741426170790 104499417129094442 22307559890427374 165441957855039942) (.w4 157840033205260898 12599499435216662 267055974783978706 120261332735824322)) (.seq (.w4 135183844634206290 260966378073300754 238093000299452622 131944584594658425) (.w4 30900741580070382 42574398045224974 267055974930780614 157840033205260738))) (.seq (.seq (.w4 291119164747616698 104923416339485686 135886101656572618 42893875140567134) (.w4 131944584594658425 30900741580070382 11751947497570318 104921105594522874)) (.seq (.w4 160092511567024842 252417729958187466 117731790488279034 157841880055351986) (.w4 37656175286358458 179800274165632346 112485746719919874 54122427091324170)))) (.seq (.seq (.seq (.w4 38774369895514126 34836417500747102 159956305417408966 291541853949857042) (.w4 291119164747612518 279860621078109590 98454541541019330 128712827772144774)) (.seq (.w4 33144827423165990 291123627310124378 96343707957793782 132930116392652546) (.w4 42018019597128695 291158382204356098 115616888441999013 197109670868884974))) (.seq (.seq (.w4 11752879681247902 166145645296812142 156859633950200410 267055974783848838) (.w4 268882641564537282 133915845653630410 169240886604534102 100982470243025231)) (.seq (.w4 164875752261618802 131944125006158362 117446823455955550 258184676931735314) (.seq (.w4 42011542852016886 212310971975170 169240272255254862 160797470417424838) (.w4 156434681292984834 96338403674627078 159390022514314946 161082952573981114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 268882641554705122 156152330159066570 159956305417412370 220716732011056046) (.w4 71646547221674 169238562799296082 132930150726832470 159390022514316278)) (.seq (.w4 291541854067691958 159565252858809262 71572299425585649 131944584402372750) (.w4 116320541325204974 135181297590276534 98032557790793410 156152330159066570))) (.seq (.seq (.w4 104498973600620306 33003969915061754 132930683177341278 133916592958935430) (.w4 45952441634459414 252417450670628010 10873374523461994 269026939776733514)) (.seq (.w4 54114846560814362 70375197443254 195415065589252206 13023086125843078) (.w4 166145645254213702 165441962146468186 267055975016632934 156855987478270402)))) (.seq (.seq (.seq (.w4 291541854067429766 179795931932986714 279861260985503490 236932599080849847) (.w4 291122905681952794 17100805279514862 269582661092311978 113788095437275246)) (.seq (.w4 128711590685119430 211883353284219542 159529789285795722 124209039099891034) (.w4 159390078327525142 160093787265503622 160515995440714198 215966441298924042))) (.seq (.seq (.w4 291546247819500966 179796198096440594 187677024914411883 160237140405847066) (.w4 252417742834700914 135181950454405114 4012347710575606 157979168561497374)) (.seq (.w4 156434505202081190 130358728999371338 270293680153888650 135181297719123438) (.seq (.w4 160237505482530578 111819019610329450 112807911047498854 119705190364415882) (.w4 252420835122420398 258047671980853938 135181555314528714 219629056227842251)))))) (.seq (.seq (.seq (.seq (.w4 258047100642597066 162627057723310666 166712095653433694 132933977475059458) (.w4 171454075621416358 168815190805254462 21885201444574186 164314194034887886)) (.seq (.w4 162486320366817762 166708436388352526 216107900314127602 19492573817668190) (.w4 117735033047417998 353147402784514 165445067409261790 252417729950060906))) (.seq (.seq (.w4 22734255360676438 270289827714504546 156575345863492170 117731790440698454) (.w4 4011669229473538 267054205295853578 20658000418378334 45536087253652449)) (.seq (.w4 56788644025535754 252417450780721738 132930116257910034 38915244822696950) (.seq (.w4 353250335850610 165445067409261790 119240467441193322 160092524641852318) (.w4 156856820832603906 125333985550439403 162204862524755362 164314215354930166))))) (.seq (.seq (.seq (.w4 166708341843628514 165441807630668302 113935596525948674 67914430240328866) (.w4 135181297615833826 123040877821107986 111676324553891870 160234546235640718)) (.seq (.w4 179796266845278734 157979168561496178 156434505202081190 104927187316411495) (.w4 170085354343173254 162345578447179250 162486380405264834 135181297615834358))) (.seq (.seq (.w4 117587602922774290 219024149852394070 116745524059506590 48383998703505750) (.w4 118997186658635081 268880829190540607 29914032797322558 118150678433825614)) (.seq (.w4 275635429763253654 117446823655048742 269025436476313978 156151857598109762) (.seq (.w4 166004929288016218 279861377026038790 31039211272081090 55944558226769418) (.w4 50737193844540850 20619474456608782 146638154 0))))))))
def a18 : List (Nat × Nat) := [(1491,12756137438994751338075871152644418897892538010612220368756750),(1691,699641483677717270458111263539175153180683),(1277,113809319075869),(2068,10506605125125055727933236879786012),(1114,113809319419977),(1586,39050271305435134816011526807836934160),(1920,281778226930852722685998324572915297927184),(146,4198822780110657664561860386873374),(1274,512551609601248058347069095952),(262,45198539017922741052123936554414751761),(793,4198822780412520035957008509419537),(333,13503521126143666757678),(847,4198966387805339645595301900959760),(1118,215578925455487100308880554887541093877549140559212790771859341342)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157979168561500537 156434505202081190 122763079338495250 123043356143847106) (.w4 160092640479222686 198657009137979850 275499562764013018 132929497810541990)) (.seq (.w4 43558254808863082 118150455061840318 275537358496011254 187676939006972781) (.w4 275501860507816678 36947449826446062 30335476649888482 52432056666620866))) (.seq (.seq (.w4 179378353591225574 164314193880747294 162627074943947234 252417742834700914) (.w4 117731996546963450 132935098419972786 43558254994723830 353250326414194)) (.seq (.w4 43980480167609566 156856979754783114 29805967099367774 112804299040430405) (.w4 125612308022888330 20622845992701374 116746696690045398 279860621000380758)))) (.seq (.seq (.seq (.w4 36810194397008886 45535984328838810 127020791040643626 197105203958585206) (.w4 186829090965757422 134341807562759846 128285431203830910 160797470415850942)) (.seq (.w4 156151806157066754 166708436388355078 279860621000379666 75855688699122) (.w4 353250326414550 165445067409261790 242737612399251818 261986092409621121))) (.seq (.seq (.w4 93945449715143750 34129367283703063 94653213194881667 160800575778657470) (.w4 96339692210688342 43839738363842242 164314215354929546 166708341843628514)) (.seq (.w4 165441807630668302 279859938102156762 115622578192748290 2463303537858018) (.seq (.w4 112804101467740838 117731790440698198 351966251256498 104782554183566558) (.w4 156856704778179134 160237780344443522 279860621161075294 261986453258148451)))))) (.seq (.seq (.seq (.seq (.w4 129132347386168590 268881963168894310 159954746378228054 75855825537714) (.w4 353250326414550 85782675428017374 242706714411862946 160234593482510686)) (.seq (.w4 135181950324642398 222478934564212418 266628295047187893 269584048536622294) (.w4 276062284980360674 98454542720638970 222439403653762182 164314193880746374))) (.seq (.seq (.w4 160234516243878370 252417450785313294 117731996546963450 116609549770754738) (.w4 43558254960905922 43839738403029106 156856979754783114 242737612360192350)) (.seq (.w4 111536549124576569 101545523178572598 213007977578826462 112804101348858442) (.w4 116746696689650982 98026600654248966 135181555265380114 21885848964663918)))) (.seq (.seq (.seq (.w4 10768099381281562 218496237189144438 104082599033636430 241157339316556350) (.w4 116746709574686802 252417729949929814 179796266799665794 38914278495551490)) (.seq (.w4 43839738412205342 114494720787288458 243127535355756774 20618121745597406) (.w4 156859337566915826 213049522847291386 45529430054339649 187682088648508958))) (.seq (.seq (.w4 124624779161437358 252417729949929814 75855673494802 46092715005904086) (.w4 157979168561497654 34839123297766582 20625448717586114 213014394309777402)) (.seq (.w4 161079069893926674 162627255329427806 135183406448582054 2604165560309939) (.seq (.w4 269590795936765523 118434039115224658 123500322257705138 160093808844673598) (.w4 215966716176830922 117731996658635202 352494575881986 156434767188133086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132933964649136714 213047873576967590 45529430054339649 283375261419769098) (.w4 56794244527363286 262693022688546086 8099812283973706 156153133169708214)) (.seq (.w4 215969379059044698 116605134528123330 76963833908930 46092715005904086) (.w4 157979168561497654 156434505202081190 27236206556251423 38354498208203374))) (.seq (.seq (.w4 27937252804334910 10768099350874682 218496237274734454 156293759080007246) (.w4 11898912796906074 43839738412205138 14849151494324374 43558254839792394)) (.seq (.w4 114494720787288458 270712240737715166 5317627075697830 189651971342142901) (.w4 269585848125297094 156434634050046882 267054347144204650 279859938164937162)))) (.seq (.seq (.seq (.w4 236794476214193922 164311178976500422 266212834233881058 243124090835370762) (.w4 165160405568916690 116605134528123522 352494575881922 156434767188133086)) (.seq (.w4 215961922948498718 156860080673722818 123498187785405195 182614250815823526) (.w4 104504837270740558 159954746292376006 132929497766371422 43839738363843574))) (.seq (.seq (.w4 156856979754783114 279859938036355422 240563883260054438 113792028798452682) (.w4 266627247026541282 191758085671159870 276063032461300258 128290095697430670)) (.seq (.w4 112804299069132222 162204845300978118 156151806157066762 117731996546963450) (.seq (.w4 116609549770754738 351966294904514 165445067409261790 272996378554077546) (.w4 71709789814462961 276061598031612526 104500576604588174 270712499488887266)))))) (.seq (.seq (.seq (.seq (.w4 269590989158813142 215966441298923978 135181297625665986 4016505362652946) (.w4 267054205295853578 27378215487345246 241160938591919695 186836890639733750)) (.seq (.w4 43839738363846222 132931331761836426 160234511971588090 96057103783924074) (.w4 237643454737616342 258047100642593390 160237960755612290 279861377026036238))) (.seq (.seq (.w4 179796198096441986 157979168561496178 156434505202081190 42157450390373130) (.w4 272963972933026790 165300949660009782 216106470092115218 157979168561497418)) (.seq (.w4 156434505202081190 18371750526747403 53556174157709830 157560409285395522) (.seq (.w4 55246037794754946 156434488013558358 1340564673991258 55943239704315402) (.w4 50737193844540806 47641072220831758 2922035943505930 135186898217798973))))) (.seq (.seq (.seq (.w4 68614916942042102 125612123423840990 160516008285507006 279861260969513474) (.w4 242107305569226498 134057850087869582 160516008291405374 96339576154165762)) (.seq (.w4 238163056805875458 126174355985733134 28785830938086874 14567844021998050) (.w4 36384117622772642 239754912103075002 117448953759728286 117168750141707322))) (.seq (.seq (.w4 156575418781077962 166712452127068758 279860621000379666 14848399925123070) (.w4 46092856728814038 4019443104940810 165441738703306762 132930038968291690)) (.seq (.w4 36420706590988282 238763569431647801 65515420470020214 85078420957628034) (.seq (.w4 98025857595807662 122802265537187298 116465178763399630 289289675343233998) (.w4 179800682185163802 116464328242564414 268798862 0))))))))
def a19 : List (Nat × Nat) := [(839,596755108650781980655656091676),(1767,4888573283619521021104255924420636),(1957,17828538382046323182894242629319380305587896459118004163297297),(1861,348489191487325020524375437487756589375564),(1428,91277957957360536114159627),(327,62567335070828462609080380),(37,76774427159673887703531536),(1894,20771499891299480427605878562875523103),(194,62567335070822962836242463),(20,9801335894423000421123963563404173490815542225653998520061075799610212363),(847,512564605664250681026366652432),(258,18909816711985992030732151650835888793564247015441),(2050,1667537752955158073808820103475546063681235508566564388894)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 288621529658368009 288585975855910365 160234546235640718 179796266845278734) (.w4 157979168561496178 156434505202081190 116464328242564414 94230257637695499)) (.seq (.w4 169801830601918838 176697782891383194 170085208286627722 288585997413322302) (.w4 55383803044758914 34697818977272842 218495038826939342 162345595672135246))) (.seq (.seq (.w4 162486380405526986 165300949779944022 96343707952945146 216107900314132242) (.w4 43980480190678582 117868980085129662 47641072205366558 267054205295853578)) (.seq (.w4 117731683011465822 67908901626679042 126456732949614166 135186898253188374) (.w4 269551072706892790 30336924022021782 240590987630546398 111676324547069394)))) (.seq (.seq (.seq (.w4 179372920450522790 161077661279392318 156153206314701258 96339898316953594) (.w4 31039211272081090 25967404484198514 267054205295984654 27378215487345246)) (.seq (.w4 279859500029250854 26005376399510438 128289610190362949 104920590105644530) (.w4 160516008284195974 96339576154165762 27378928566472450 38359433283013911))) (.seq (.seq (.w4 22730837633729094 219062000292929190 116463005443624102 160657235351246010) (.w4 215966445551161810 4012205996444914 51300332817285130 211585161953282)) (.seq (.w4 156434767188133082 160094083579708702 159953114204803590 132930155013149186) (.seq (.w4 67908846902123942 179795918823165426 130507304939884886 134060487299107298) (.w4 160233073014148842 291546247815959054 179059801255382786 134335665687041922)))))) (.seq (.seq (.seq (.seq (.w4 226520515933047718 180078583679621514 67063193519459286 98588683173037942) (.w4 160092670544909026 162204845298749958 252417450740224522 279860621000379666)) (.seq (.w4 38914566385241330 51300152388157842 165441738703044610 243127535179993438) (.w4 156860080596258070 182189469763280591 179089624539927554 291545410297336266))) (.seq (.seq (.w4 179795699880234258 14144240022525950 49752040016250422 494129585520642) (.w4 46096314324550882 156295648808207114 165445067416080734 46130768514843618)) (.seq (.w4 241161913369955961 96339700620657262 179796198231183106 36951546093736298) (.w4 351966170385878 104076921121604830 156856704778179134 160237780344443522)))) (.seq (.seq (.seq (.w4 179792976855110238 117876114286251778 123500700368799007 210619086623809006) (.w4 156575345872673618 166708436435933178 104783975778160322 118152297649867374)) (.seq (.w4 50779589592552438 50744113145256137 165156849297071502 4011669231570194) (.w4 27378262626729994 164315074361236222 156856704886575586 160237780344443522))) (.seq (.seq (.w4 114634662521836126 119001056336748014 164314193826090402 117876114175626526) (.w4 43839738363839242 166145567987405194 215966733359321438 96339898316955046)) (.seq (.w4 179796198231183106 104501563342819690 246085462202453178 215966733359976906) (.seq (.w4 135181297619377574 38600854414106386 34275473459054126 125330425102405122) (.w4 68474824883244330 77059347816975546 267055974930779770 132929497766367682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179795888824193386 121003181027565330 126174965904380665 86487002906432914) (.w4 247066394083790314 39900433061844958 47498904468128618 19921920201785818)) (.seq (.w4 114630690852504098 239753499303543318 269584039778124446 165441962146468186) (.w4 156860471404203282 117311871341497310 114076159039439626 159956305417408194))) (.seq (.seq (.w4 122797055820237742 160234580592366582 104501275573063426 162203552559727158) (.w4 58479688500580098 27377021490371098 179795888881996234 1619200742430531)) (.seq (.w4 215966724866376966 156855987517595046 8241128505312010 125330545195549170) (.w4 19917543837863278 30752359029081546 3729661553082374 215965423331514178)))) (.seq (.seq (.seq (.w4 135186898256731558 65799562714615490 161081230220004318 160093782849948934) (.w4 279858568037701443 124625779800313199 215966449897510930 179796198119513510)) (.seq (.w4 291365611118203242 89582128021052726 177968414623206862 188377542772198762) (.w4 70482608592306 160657235397512682 252417742844006866 156857417718631090))) (.seq (.seq (.w4 58478481647930538 160092473009445402 17671095526165234 210614486843856890) (.w4 22733994438365538 256497823224532674 104926336841090002 7251784074857606)) (.seq (.w4 70383782007574 195417689814270070 22732929144522638 156575354221959010) (.seq (.w4 165582699634823794 159956305417409126 132935098419972786 58479688585384950) (.w4 27377021490371098 30898271901913546 112804899041149066 192041454865548590)))))) (.seq (.seq (.seq (.seq (.w4 176699604015844590 195417500844884786 4855449794314842 123075472781279878) (.w4 166145383304073686 215969379059700326 135181297619377574 67345982869409474)) (.seq (.w4 58199837179184766 117309612286085970 162627057770103562 4899168457919218) (.w4 216811995654063177 118572379876429262 123500644346042994 100418549606194078))) (.seq (.seq (.w4 4858967466909326 159956305417407854 279860621000379666 106894909314371266) (.w4 161081230220003194 160093782849948934 114633747882547010 3871408521674890)) (.seq (.w4 269583266704457734 215966733359979422 135186898256731558 28753224620117698) (.seq (.w4 188382469061545146 1619200523305070 248756699932328502 215966733359978306) (.w4 135186898256731558 172726476822875842 67210987639212662 128284258711309230))))) (.seq (.seq (.seq (.w4 175014576626270594 23573535745578218 160660069986009134 165723462896783818) (.w4 96339692258269178 27377021464153858 179795918860913834 156154636506041074)) (.seq (.w4 106614854749232914 210620340854785654 160234511871970470 135181297616231846) (.w4 98592097528907658 289611107351072242 129550612755058201 191898226229577902))) (.seq (.seq (.w4 72974382903400086 74100287020534742 219200689014507130 160656728632264554) (.w4 252417583924711874 67909894853954226 125611217149169086 211706629493166422)) (.seq (.w4 126986861753206062 131525168130623662 106752118785771130 242142098022667750) (.seq (.w4 128288682539289734 113788520791869130 21182562065129290 215966574441070702) (.w4 21219769258679718 0 0 0))))))))
def a20 : List (Nat × Nat) := [(194,7637614144387568705596),(837,673501950846284142786331926545),(859,584370570249263730847634317385),(1488,512569139136308431313671798801),(141,512559165498296610622980472849),(2057,4645184368074096710382599608082447),(526,4192851830369769161108591067874972859749703710),(1504,411090012525550288118170586211574241050641),(150,19540979887171998937690547618421393194283416165426511069459107954330710570133581174934178894078482185988811661326)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156856056177820249 179795918860913834 163193658407455474 160234838410072610) (.w4 166708517900848374 13584884923830786 261666822836391618 116463005483204842)) (.seq (.w4 160655285599409054 215965238707687890 135181297619377574 125613695293130634) (.w4 55211670632993110 50878322380444674 38632464322069570 211739553398200326))) (.seq (.seq (.w4 56788643894203158 128282759879790314 165300954085787338 159956305417409118) (.w4 289572147674287346 117308259368768242 3593756058128910 49893091065663170)) (.seq (.w4 212328350942666 156858323849380442 51301074751816458 171919064740990114) (.w4 17665756811822050 203441311609459418 58196731798162038 21183030163605366)))) (.seq (.seq (.seq (.w4 160089307471875462 156434758600561110 96339692258269178 67910624996298498) (.w4 125611217149169086 19923191758131542 117308259368768242 162205042869732106)) (.seq (.w4 75613976368962 195417204482969322 128287402530374278 106611523099235118) (.w4 219200689014507130 160516008323516266 165723166549283414 96339692258269178))) (.seq (.seq (.w4 67910624996298498 125611217149169086 170653041786687830 162625747758551498) (.w4 242108847446102658 171917402713687498 3729545617540206 128282759675450802)) (.seq (.w4 3593987987408586 125613416023531558 162627117893621570 156434483727895798) (.seq (.w4 159956305417409126 117309483409019522 59748382245225226 17671013977753786) (.w4 241999887315437302 219059633818240882 160655620498332838 116746696690045386)))))) (.seq (.seq (.seq (.seq (.w4 159956305417408854 132935098419972786 277152997437674486 240036013512262134) (.w4 100418034150476934 65797870390809518 219622635228694410 161077661266680518)) (.seq (.w4 160093787314525370 215969379054326230 135181297619377574 156857417716539154) (.w4 240280471152692486 267054274030536362 238731663116669942 160236990030482146))) (.seq (.seq (.w4 118189092754890514 124349922795001201 276344413054508582 268884484166585782) (.w4 104498764246224158 290842246959398914 56794244531560134 165300954075041014)) (.seq (.w4 135181297705488990 114494733685563154 106892130361739330 160096067801516062) (.w4 163047492017653686 160234717990556130 132927620863562254 267055974798006082)))) (.seq (.seq (.seq (.w4 282638181655187906 112806884495263182 279860015417589910 156857417716535042) (.w4 58479688500582210 27377021490371098 189681069646352842 104925877245516409)) (.seq (.w4 281129543333513966 135181297619374534 114494003482271506 61616062626465494) (.w4 108863782447156657 191198035035231770 63968686766104162 161784471116253998))) (.seq (.seq (.w4 160515995438485998 252416248191717850 132929497766367874 279860621161075702) (.w4 89163441711911415 256497837252741378 161783783927385510 124626488446618534)) (.seq (.w4 269583326869396954 2604182617658638 166004826162398174 291542588607109114) (.seq (.w4 132935098419972786 95634218056487926 58479847456181214 58197930143848986) (.w4 92818871159425874 117309612286085986 162627057770103562 112804101510957923))))))) (.seq (.seq (.seq (.seq (.seq (.w4 279860621000381014 286053890961475863 275074919510509294 61012074247687638) (.w4 291541270053850538 116609549770754738 209491245540249282 160096067801515774)) (.seq (.w4 161079031237248630 160234717906799878 290942071495266830 78634520218010) (.w4 23158689404095810 156857417716534586 267055974797743938 241611918547292610))) (.seq (.seq (.w4 54396596175308217 165866785852162886 290941087905157742 210157155467463066) (.w4 19219010319092922 29492550431736230 238201873432120642 116609549734580574)) (.seq (.w4 215962206407691230 241578258888593858 291542670073075390 209488823114338826) (.w4 241161913430509134 235103758935987190 160089728484577762 160237780269210278)))) (.seq (.seq (.seq (.w4 120440231071650154 286615372078452037 215824591270124958 71586619660254) (.w4 114632774021614894 120405849913891338 35120254894540950 160656737183139406)) (.seq (.w4 215966445593891338 132930116403532226 85359608312433846 161081230220004426) (.w4 98028546190281990 105209813255527110 160237780269210278 269586784356209002))) (.seq (.seq (.w4 119559238880762579 170929315318931470 114632773945068846 112804101340203830) (.w4 162208182564363506 96338403754446070 106893217124912834 160096067801517170)) (.seq (.w4 163047492017654486 166704390437278178 179799500891689486 81846174643330834) (.seq (.w4 102532047157140902 272819781255270146 65237862429297850 115337560752201030) (.w4 97605053855500430 81846209128631010 267054287008762722 279860621000379666)))))) (.seq (.seq (.seq (.seq (.w4 156857417716534514 58479688500582210 27377021490371098 121494766929252810) (.w4 177963720231945042 31033803997910266 40180567958159478 35122144655377530)) (.seq (.w4 116606066581115402 114071228293386602 159956305417404486 132121373985276274) (.w4 263677441837433929 136167559642153930 238766910757211818 267052375654993530))) (.seq (.seq (.w4 197808547849899250 105203624226396786 163047492017655030 182610509802443394) (.w4 106893311679728306 117309612353193598 269587544619156234 156855987380749798)) (.seq (.w4 135181950400927554 11335975655347447 11893505330058490 492591946858614) (.w4 214977744008316018 124626840574959006 197813809225995510 162484640866047046)))) (.seq (.seq (.seq (.w4 165723445721371250 116609549734579474 58479688545932278 27377021490371098) (.w4 215961751192277450 269585848106818982 156855987380749798 182646200924706626)) (.seq (.w4 38213756514536393 29343880174703470 34136887666475010 128003406547193206) (.w4 238763131210237850 123077925067492986 53136628961317958 102527335440915754))) (.seq (.seq (.w4 58478434397129694 160093787269437978 156153313688359382 159956305417409126) (.w4 279860621000379666 156857417716534514 94828275863719174 116038950541397601)) (.seq (.w4 38462638097502670 4157874087855190 156153313561482094 159956305417409126) (.seq (.w4 98452767696325874 198795801917852806 278737229370695070 238908769290748130) (.w4 162486315927014938 179795918904303710 163612318969696798 152145066))))))))
def a21 : List (Nat × Nat) := [(1488,7637614144385354006558),(839,8356865325844583852907639435902992),(352,5030352056258989208677038783111213),(673,7637875365261859168316),(1424,8843734763592567564888348004130857),(1160,1392128304074595343479308107472189880918751293615253373630127395978379681304024641006634788866510329387294421170167857163)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58619515492569633 58338126386367458 92818553321753562 53136629053459438) (.w4 135186898197479794 209487826823482942 215966462746103026 170648970145763778)) (.seq (.w4 117308259368766086 162205042869732106 116461313356239395 106751165260829218) (.w4 53132316967900822 215961751055310122 135181297619377574 156855987477225234))) (.seq (.seq (.w4 156153730266240834 116746636499292914 166708517817093382 92818307531510274) (.w4 240912925686959086 62842546475048209 59750414869005946 59780342065203386)) (.seq (.w4 127015748863331717 19359060610975126 38211411352159746 86489090147556958) (.w4 170085994283737166 55529205080196638 273382573288523162 218498509203247558)))) (.seq (.seq (.seq (.w4 165441962146468186 61011082229122022 96336904800111778 107455904949274998) (.w4 162490327433942718 172761496915348774 95352906147760758 105206802415289974)) (.seq (.w4 215962206567861822 219059724089758146 162625747758551794 279860273169371778) (.w4 258043917944296438 156855987517854242 135183122919792038 38350972055358103))) (.seq (.seq (.w4 127016289949522470 95350041463693250 58338521528600330 240875469152914594) (.w4 277186398235333662 59751290832880902 219059633677076382 163471585776311462)) (.seq (.w4 209490644192662258 162204845175278854 165441682936631822 166708436435933178) (.seq (.w4 116609549770754738 27413412765699778 93101123649081981 62841219192784518) (.w4 166567784856196931 116744347280149574 160093658428809310 159953114204803590)))))) (.seq (.seq (.seq (.seq (.w4 197810638442697218 242423903644354950 106757783915531762 71567854003881846) (.w4 267052908272879758 279860621000379666 33011168137515370 162345578488599266)) (.seq (.w4 162204836711174602 93137089541243786 37087044851273201 190214010529189502) (.w4 134334385769611898 213294971489422874 74382367534027950 104218302762389898))) (.seq (.seq (.w4 166570215636536582 116746524891615702 166004916394857074 156856056336816122) (.w4 170082262098316522 162486320277688774 129549830992236994 128286277257986978)) (.seq (.w4 66749838165477974 73538599756043994 125611217044965186 277048431140216106) (.w4 65797380806874770 79308016431597634 166567784750453290 170085208281517630)))) (.seq (.seq (.seq (.w4 160656728632266174 160797479005393414 116746524893188610 159956305417408854) (.w4 116605134690000658 31880591049036790 27374448906011554 285072674435075778)) (.seq (.w4 104921827057011170 267054282714059426 156857417716535042 200307640260692722) (.w4 73397020651358422 271838210504070706 160797474673860146 32725024512740598))) (.seq (.seq (.w4 58198235011681178 162627255335193426 110693584639954122 118149815383034234) (.w4 179796266950663786 235103758917764986 160093782939734498 27374414325947886)) (.seq (.w4 98030946232929986 123083293834910339 179800681977682562 110693584639952882) (.seq (.w4 161081230220003706 291542592802590142 27374448906011530 262690126821691074) (.w4 271983556657872970 277043930040700330 159956305417407734 116605134690000658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31880591049036790 132927393153490414 110692639550408770 123783536817538686) (.w4 64918545718514122 110693803516561070 160377542778226510 279861385564459462)) (.seq (.w4 269583631863059446 161078112044778410 107173608562331070 98025496917775910) (.w4 279861261012242890 33011168137514754 65797642820584202 37084818981490110))) (.seq (.seq (.w4 240313013043008366 116746636668376238 215966741949518450 135182135086354882) (.w4 16537992764391538 43558254807291166 156856979615322506 156434496488545702)) (.seq (.w4 71850046457323058 31882528033017270 27374448906012494 37084818996694722) (.w4 37123023711834990 284221473191561421 96339773763686862 104498583792066322)))) (.seq (.seq (.seq (.w4 33011168155078078 116609906226961970 58338946681474754 58479714283620414) (.w4 193551501939640386 122935327912298682 102811993037670466 74241299346949762)) (.seq (.w4 16542459629866422 351845872107942 104783881222161622 269586436429647110) (.w4 27374448684630946 165441691572572514 267055974936154726 135181950460694978))) (.seq (.seq (.w4 166743526237474498 65941571400439333 160231466672264558 25125577016447502) (.w4 215966565930702014 120545715521920422 135183844501954010 166712095644782310)) (.seq (.w4 112808803346784350 128987980564469634 58477193180941122 117305227191590630) (.seq (.w4 43564813355648090 3729545608496238 156434608276313610 215969379059438174) (.w4 132929497805692326 120544650371076458 135183844501954010 166712095644782310)))))) (.seq (.seq (.seq (.seq (.w4 34833702152675422 6404047677752058 7249172519394074 4151878313508874) (.w4 68469679453572506 130397253776116922 269585848039050606 166144116161582602)) (.seq (.w4 215966741949649510 116603949156474278 268882650233638594 134197320630341074) (.w4 291542794777465174 104923059695422663 235109681670851718 39195637576831750))) (.seq (.seq (.w4 42016700983739554 212323893839062 160089006824423426 156434488019456458) (.w4 267055975016632926 161078842273370562 115056790191147746 124485497576164870)) (.seq (.w4 96339576170419190 166712452242280194 189088879529591947 43563073856018286) (.seq (.w4 165441691569295818 60170192008056514 114634195519998126 215965367523278918) (.w4 68472527002869158 128988848080096890 268882650180422934 156152338842193666))))) (.seq (.seq (.seq (.w4 291542794684272082 31599184681275755 106894157712131018 235108414655501566) (.w4 116605972086329798 38178255376156846 112804646949290982 71713745616309546)) (.seq (.w4 71547810679406 40887837522465130 114632773881103170 120967850649783814) (.w4 104499421283551406 116603949156732110 120544650371075778 135183844501954010))) (.seq (.seq (.w4 127587073882001126 115096978282581190 115061123762296329 134196994295795042) (.w4 135182414329352834 135222439222776150 135182465713636837 45251922582803030)) (.seq (.w4 70375227202086 127121255545765998 170366687538519762 58619167573220002) (.seq (.w4 66922726622692986 275634880020154858 19354993137614854 278169026607518874) (.w4 52183244957093126 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1711,4888627753889825636562329649905680),(1488,8133843002243998610762645051400365),(1696,124527661378480713852231827),(619,4888605470666813284866174728953932),(960,13892739145),(377,5423671556180554276881),(27,3044285854639371545886608524030157882965196811),(370,5658366102446901608018573803873231182346694208683089616972067093410560630065054383598875714281265819698778694130060861384562080705534689834864042983752230222315418794531586059)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44404122881169373 160652781445121238 156293943802794502 114352802178863706) (.w4 156151806251961058 279858117061838730 160237140362469030 188381867804920998)) (.seq (.w4 239746725991222442 33002990433402990 165441025969426170 159956305417408862) (.w4 30790451047636462 148835041547063593 156994285459411026 147849252114075742))) (.seq (.seq (.w4 154041710186271006 149679015551504530 150664169380974866 151790047814029570) (.w4 153056663828500718 168115553515016406 162346355873878694 166004929283297730)) (.seq (.w4 153342390713523986 117450397010170550 151085802134378494 148975194966528182) (.w4 150382496833540214 116745872153186786 150417964681335382 135041174322092009)))) (.seq (.seq (.seq (.w4 277893117929524482 166847150800439162 146301096788824598 144752937167818802) (.w4 143486256821506058 142219589360751174 140671421152432058 139826966156480406)) (.seq (.w4 139263999022665602 138560290105397106 137856581188128606 144327546494584118) (.w4 161637016119084358 137720224478593030 117450255334578110 241435734910766918))) (.seq (.seq (.w4 30751143357514274 113931745054625626 276062332342305154 67905956472232606) (.w4 1619200572591606 160516008323779754 156434608256651786 146164031558586974)) (.seq (.w4 165300653432836442 137152872270860806 136589905137045302 136309138856677158) (.w4 134619833721492034 165721341168913682 291541824105284522 135186430047620274))))) (.seq (.seq (.seq (.seq (.w4 279861261014600950 125751563753787431 128425331317874046 291541823979593126) (.w4 119987249455369490 159953045508919978 156153283720712674 162626293219398150)) (.seq (.w4 116039792203960347 78891284538262098 129698067460856978 18931831585311934) (.w4 207943657244918294 145033505997259238 38914510398620094 351845868569182))) (.seq (.seq (.w4 157979168601736410 215966724760998342 116604601967910310 291541824105284522) (.w4 185565962602481566 160232622199344014 162627122189373890 107033095491094274)) (.seq (.w4 110974123117184642 119986884354705030 116745872153186342 71327262911959638) (.w4 130648033630559941 127158260145654002 78884425229996882 203580614706141370)))) (.seq (.seq (.seq (.w4 112807361218549350 160092417283002110 134620477970518482 96619878767595258) (.w4 265221624378100914 107032743296173722 58760394678273666 65655818676012886)) (.seq (.w4 168256797823671742 98032248523527322 264521025103142674 116746700980949590) (.w4 215962206461169410 129656226993741222 222296377019667366 184018378642364358))) (.seq (.seq (.w4 249183829989199614 128429991205608122 159953109826995866 162486380405789130) (.w4 291541824089297422 68612474177920494 98032248523523750 58620430287570690)) (.seq (.w4 58760347472693074 65515076890593110 65655818676013786 264520548324285886) (.seq (.w4 156153283583086338 184021048946040594 128426838732244670 21885386193438446) (.w4 63123785131166934 65655827225839226 68611353143215942 98028099599932862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 96624512917115398 165159005386251614 226064030853828950 7529457790682374) (.w4 288867532605955762 271560330429271434 96620394037839598 279861260969516382)) (.seq (.w4 1768115754828714 159956305417407938 119979415463464150 240771698473894558) (.w4 218356831017705049 125752422747275622 168118203556765054 107315184737129206))) (.seq (.seq (.w4 58197178465847418 63263414477981318 160234584886413050 267055974933008906) (.w4 96619878621450690 279861260969516382 291541823884954866 115619765977025986)) (.seq (.w4 135186584597106002 58900800377557590 92823273501822346 114771746123874306) (.w4 18652843407119946 17382460816694642 12604442689473798 162627057766039766)))) (.seq (.seq (.seq (.w4 264521025079284062 33006533904895222 123919412455476986 159956305417408550) (.w4 119979415463464150 165159568152134302 7678557766582803 89301658073235834)) (.seq (.w4 66929405243100398 125749029653905410 241296212701938194 162345595747242494) (.w4 264519057984262610 33011481707220214 123919412455476986 159956305417408550))) (.seq (.seq (.w4 23155197445082690 135186584597106002 10592414833906262 185569278418026498) (.w4 117305227014766806 68899438130302346 119980626632574866 162627057766040222)) (.seq (.w4 161078163819532638 117731674384178526 1768115754828714 165159568036531650) (.seq (.w4 269587540423677946 19774147725132447 196225161917701810 280103317703033326) (.w4 209632369533716830 216110374130097874 135039353299730926 244531890693932542)))))) (.seq (.seq (.seq (.seq (.w4 2748102668648450 114631068677377526 181766127742945018 160655762137219182) (.w4 156434488017621510 96620394046231130 279861260969516382 1768115754828714)) (.seq (.w4 165159568036531650 269587540423677946 98730081889976991 269021497970853758) (.w4 117446256592231114 8944091170541086 54395346357657298 131659926799188442))) (.seq (.seq (.w4 213851951445509274 157984425844087550 156293879379988950 96621334643937630) (.w4 279861260969516382 114639379442630706 21886597153885686 134905109629174430)) (.seq (.w4 159954746268524638 135182796529409446 172057082640437846 43559607945598942) (.w4 196259013774607470 62839673149394182 1759938027389550 156430725612244418)))) (.seq (.seq (.seq (.w4 134620289090918394 291542747398082298 175717305245998574 252699449602543134) (.w4 235248327645400318 97885953345134370 9781841758325314 131659922735956102)) (.seq (.w4 280707584230885574 2607257953045842 281267364441038290 162344216854468714) (.w4 156575414486110666 165441962146468186 264519057984265222 132648542516481270))) (.seq (.seq (.w4 215961729828982822 123920382995537318 165159568026705390 254527764574740574) (.w4 223007103839965690 283096956089079454 216110850944599194 252412799204793806)) (.seq (.w4 221592199766806258 92818308539157778 234122475011378158 161078945392036538) (.seq (.w4 215965457606971918 156434488071623106 267054428864843514 99293912421044830) (.w4 128425327030765186 264524650029845654 206408950 0))))))))
def a23 : List (Nat × Nat) := [(123,90674048639027166918713355),(1033,1085462078061879361),(121,8892105348435684171823),(1574,25913353452524129543890796957764843601852745760774075701370911)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135183122985326745 221631314183654582 267050713456513417 134900990878880094) (.w4 10669761921486594 3736306117450857 117731017155346434 234122474950036930)) (.seq (.w4 279859444240944278 132649002004844998 264521025102877130 116746700980949590) (.w4 19035070795288322 71079574700578 119986618208554526 113930512375160074))) (.seq (.seq (.w4 66927957910033434 88737071807142202 71424599727480726 92818497487177854) (.w4 92397418938041978 168118070286420418 185570472316965542 128425327016745898)) (.seq (.w4 123919412215218662 160234584886940102 215966638867288530 134900990873771430) (.w4 96624512915808350 113368812245163358 135183397844881082 204708562023063314)))) (.seq (.seq (.seq (.w4 58338521522178174 185569518879050734 88737355300542982 162345578460289130) (.w4 162627126483554754 264519058008906758 68753722803162358 165159881557214138)) (.seq (.w4 230711073798950658 232852805413312186 118432823462790878 58338521703715654) (.w4 106752664186461986 160377972438402690 160234584886940102 68753722747723246))) (.seq (.seq (.w4 33568882552934074 165159005386251614 234120306095624534 234016389258088982) (.w4 128426619586288933 267055974853839046 165159568026440130 234261163844339871)) (.seq (.w4 233977863409049378 234120305907276714 113365071283948258 162343641448386234) (.seq (.w4 135186430216966594 269587424364662006 123927534078824487 165723462983549606) (.w4 156156315981912058 134482897404890874 93521841337208870 162344255642210950)))))) (.seq (.seq (.seq (.seq (.w4 157979168561496178 165445067426565382 156434758576967410 202734205365944435) (.w4 88737071740421998 48906399727165334 58477764356669450 166847872387715466)) (.seq (.w4 159953109910229914 156433281231032786 291541824114856542 269589314116062450) (.w4 165159550856662766 109571188259131138 202740128125880586 17247684615668718))) (.seq (.seq (.w4 43843745564918678 169522086589832022 88737071740421646 160234516134961046) (.w4 215966724760998414 264524650055277990 291541823999642870 269589314116062450)) (.seq (.w4 165159550856662766 168256806408883970 58761093825926042 267902396933020142) (.w4 98029048827679202 134903537876667842 269587097918578782 116745872153186034)))) (.seq (.seq (.seq (.w4 253723047820464726 2463019914698477 253682984242315310 215966733359978550) (.w4 269586767229820326 165159568036531950 233555655171938359 267902396980725590)) (.seq (.w4 123923020142414562 155022397111992326 23720191953012074 45394495169954730) (.w4 165445144707010286 279861377073616890 161082952573062898 165159005386251614))) (.seq (.seq (.w4 263675701552976214 128427079373232878 48208596454542550 76210679282864522) (.w4 2323957411807254 1901968394354746 98031836173639490 156434496706776242)) (.seq (.w4 134620473680138846 269584490854419662 116749819242416830 134898641487335766) (.seq (.w4 281589427005492994 271130773514290673 125752963799129414 46376921761782510) (.w4 217095755679079474 57640228616740626 267055974925930798 185570970593985454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264521025102877130 162625730621149526 291542747398082298 267717950645667586) (.w4 353503771297098 157984425641968794 165441691666546746 123920370015342322)) (.seq (.w4 159953045508923202 162345458330440162 135182474442902774 135002499327136342) (.w4 266771828457806574 114490331433868698 155027065991008778 123920370110633978))) (.seq (.seq (.w4 216111310520000322 165159568026443174 67205541762735547 89585907538267426) (.w4 135042840732306166 68191232439950078 76217521236808842 160516008323516162)) (.seq (.w4 252417729955697114 269584490854422522 216103678498114238 160235293669133762) (.w4 156156315871285698 134901845532021254 42715079744364638 267054205295853578)))) (.seq (.seq (.seq (.w4 165159568026440286 89581443971256670 243128132277570294 279861394154394818) (.w4 353336493543162 165445067409261790 135182195264261874 186129345289097814)) (.seq (.w4 76919984621558578 125751026828119618 279861394154000854 156151806251962850) (.w4 291541823885090286 43839738389010430 134620456594641290 186165286731976450))) (.seq (.seq (.w4 254807857858547301 135039804151110294 266635312919285406 186128822317555370) (.w4 58619223412771198 43839738396345534 160797483298265086 134620456491618826)) (.seq (.w4 155027065793617390 168259761443379194 185570970593985454 264521025102877130) (.seq (.w4 162625730621149526 291542747398082298 86349946092160191 71567742503427146) (.w4 135183397859168726 53974460168642030 131667967230148610 267055974793288342)))))) (.seq (.seq (.seq (.seq (.w4 134897894178755010 271174852867198722 271134608933329221 67486114679557698) (.w4 135045370400015654 217095755806081082 123920370001446142 185570472419073858)) (.seq (.w4 160515995440714198 161078163819532814 57636766856453470 291542747398082298) (.w4 215966402637140270 128396367056936358 125751026948180086 156153283720716050))) (.seq (.seq (.w4 67344810285145582 162908734542251646 135183311918797250 109989076680215143) (.w4 128426976191907830 12604434329443742 1900967644826806 58335699740065854)) (.seq (.w4 157984425688237278 281550316988732038 162345595667157302 156434496609391066) (.w4 159956305417409118 115343268857581298 135186430012230826 269587424364662006)))) (.seq (.seq (.seq (.w4 123919743112745263 65661239079931114 166847146505340990 159953109912325014) (.w4 134900990985441882 135186430012235870 10067495837437174 634553541525514)) (.seq (.w4 44164614052971750 114350220765240941 118436212327746739 44126865670347962) (.w4 162486320277686410 60028020004557326 68613019573493230 58197973005567610))) (.seq (.seq (.w4 202314020263233350 279859487301373194 216102720566267330 264520990795305262) (.w4 166004924984528118 48915174353864294 267054205295853578 165160216566501982)) (.seq (.w4 196825295737294594 98032248535979638 166004924945599938 264524650055276538) (.seq (.w4 134898641523117302 48912872269881438 157979168561496350 135182465855593894) (.w4 134729549734679126 33144943618497598 213572920408083586 130432446674835306))))))))
def a24 : List (Nat × Nat) := [(1915,11543928905),(541,8397313761156556189622107319427102),(1701,2709779895994949207042176552509476339129586551971855466527),(665,71029815898201207897333790),(1099,5423995841743883345933),(812,703187724603559125739706089483),(1999,44433373935584034849038367),(926,755622730084729069259228575631610005785573190731199070757927928981627126991120357153558600242994524221490590266046329822226336202764)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67205163692658297 76213471088151818 128428664214722010 160234511872496070) (.w4 279861561662837210 269587424319577438 291541823907892498 353336272689150)) (.seq (.w4 165445067409261790 135182195264261874 115200975437271638 131662224636052430) (.w4 58762022637602938 185001281780390694 168112422449121418 93662879584951666))) (.seq (.seq (.w4 162345595785121270 162627066354012610 291541823979593126 269584490854420962) (.w4 135186430216964798 154745633866714358 131660463865634623 244535507266635042)) (.seq (.w4 160655367049905854 215966574440681990 134900990873771430 116749819131797598) (.w4 68190893214470486 279861535864589814 17663970216811303 63091999307271430)))) (.seq (.seq (.seq (.w4 113929009073948290 1481525521751486 31173652171394226 7957099280662530) (.w4 160089865846070598 279859448440491178 154745633821629790 128430420880984202)) (.seq (.w4 215969426297657178 268042696382419394 134624304762259046 158866027922001666) (.w4 271414846971779733 58477437883449702 75930196512933498 268035919040682798))) (.seq (.seq (.w4 117310359615249778 156156315871285706 76918000329626118 210336095732440558) (.w4 134624304762259046 165163592434391034 123886522660228866 72462549847218)) (.seq (.w4 263671927247280162 76917055357780938 279864245906116350 244539565891850542) (.seq (.w4 134898641573580354 159954746268524638 281408733436386726 135038691878149571) (.w4 17808143565129866 210336095732440514 267055974835232574 135182474416820674)))))) (.seq (.seq (.seq (.seq (.w4 279407687889785430 38637893050109138 134616479455444994 134897894159617230) (.w4 162488734007107678 160233210520602282 215961905813459426 123919743045410214)) (.seq (.w4 241296212700503486 162348919925049530 264519062415937262 132653623462792438) (.w4 129662579227300438 59041491750027526 222722639528926466 33147159727772686))) (.seq (.seq (.w4 117029662142435066 72974219667118738 63404057522144890 192743269596595934) (.w4 162627083533882522 267055974788566198 267897590814806466 78609251022473042)) (.seq (.w4 134479624619363226 116749819071897406 165159568161706326 134898615857086823) (.w4 135183397832958046 40743526539632055 217370010799113306 34130436733996130)))) (.seq (.seq (.seq (.w4 112808499415553718 7529840275820286 110834880464754682 267897590833941622) (.w4 134904246364604242 117028356357431390 76492656876001938 185568260454287950)) (.seq (.w4 161078936802233606 96760212408963590 156151806251966226 281412835101575354) (.w4 117062531409448634 66642604581263029 160655457277643510 291546247821857234))) (.seq (.seq (.w4 160235293563622058 156156315871285698 125753908788924934 38880766052732674) (.w4 272680049778689470 121952991484642114 22310772660176818 56788643894204238)) (.seq (.w4 113927535904100094 185001934676104206 63405809886496658 107454852709681178) (.seq (.w4 185568818879466458 215966638865190150 161078163707862438 110832831572544682) (.w4 267897590833941622 78609251022473042 134479624619363226 116749819071897406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291541824114856278 114107044153986746 156290714041385677 43558254824329818) (.w4 25302337542099338 170788195661056605 58620129726240894 264524336471022282)) (.seq (.w4 112806051306999030 165159568026312466 125751026819173067 58620589239633790) (.w4 269585848031058634 264524649996423686 156153283583086338 282397172883688567))) (.seq (.seq (.w4 92818707989594470 97184898803239918 352150834581246 114072555614045406) (.w4 58619176341671362 134477859209943754 160234584827436862 215966724760998414)) (.seq (.w4 134623948303310246 264521025225428730 269586178815757558 281443917808471738) (.w4 123922349997628049 232857065881542394 185565210998671070 197813688954325998)))) (.seq (.seq (.seq (.w4 2470922722281614 160234584886414518 267055974933008906 291541823979590082) (.w4 281408269549638114 264524336471018170 134478112685231350 197850264951787266)) (.seq (.w4 281832483452033945 260577811402656258 284923455539449410 125752637485286318) (.w4 96619474874209782 162627057766043374 159956305417409122 291541823979593490))) (.seq (.seq (.w4 156151806251962850 281408269549641198 219166897385180930 65235302689737834) (.w4 60167348685576090 263534728781171426 160373810450866282 166145494973354438)) (.seq (.w4 166004924993179998 279861377073616890 156151806251962098 132653310056271610) (.seq (.w4 165159568163147090 131660893390539911 54961908403477306 66783492419164142) (.w4 269587557504452462 276061627993626690 165441983721049590 243264763706806622)))))) (.seq (.seq (.seq (.seq (.w4 170791193506548098 96899772979415658 162627122100373110 66078044035027466) (.w4 175010565136124234 166141350334635958 291964684968074590 135039353358323026)) (.seq (.w4 215970573031640198 134619455867261378 261667887996669698 154885623909254026) (.w4 61437396421254218 204845125951755854 166850470914757298 85641254996085442))) (.seq (.seq (.w4 58759677414804074 65937529842632322 496079538029430 276061924316220918) (.w4 285635642772232962 162486384700097206 166004924993835534 264520217649027066)) (.seq (.w4 119986935978200310 218498998731218750 156434487973187326 291542747398082298) (.w4 56827809906233946 217369052921405037 244957616456274998 260579039616898298)))) (.seq (.seq (.seq (.w4 13446810335383106 120967652990984098 165723445722157514 134620289090918394) (.w4 115339287568781050 135046207975788218 104506125736283270 264524336426585838)) (.seq (.w4 156153283583086338 7959809404998247 238767039665081578 60172640047925074) (.w4 128426739914705634 13019289511861534 104502642544934982 135039353221483194))) (.seq (.seq (.w4 132653670673747078 215966634570224134 134623948303310246 134901647963528542) (.w4 269591556123201282 160658064333115067 116745872153190162 132653309930181206)) (.seq (.w4 157984232591496867 30477326447874358 217370337146117998 156574001324032922) (.seq (.w4 156434488071622386 291542747398082298 7532949736985178 7569521478146042) (.w4 73823162909529401 60061555148921374 0 0))))))))
def a25 : List (Nat × Nat) := [(1494,2596457948735790464436858240909323),(942,12886106185),(1448,226509260922908),(53,5423914754959418318877),(426,488947325262307177538116592858454034823499208694567261933905257919554024562129418945630306348)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 268601158050186921 131662546944986690 160655337084879062 162486380405789130) (.w4 116604528978104050 85218673129623294 101545128038959682 203860646551684738)) (.seq (.w4 113369666889254730 162348919925051066 165163515101252282 135183239056265558) (.seq (.w4 210477733957045494 41453076768689354 209068371685214334 254808884227015662) (.w4 60728460457743718 116325197287066790 206680150834613918 219905033595721574)))) (.seq (.seq (.w4 92400382459973110 58619167565089038 78466769947526778 134477618715888790) (.w4 156575418779243014 159954746378228322 264521025079287570 116609236257672438)) (.seq (.w4 156293102043205306 165159568026702174 165445067416084574 92256767308761787) (.seq (.w4 113226279436754182 121953021662529834 260864783914703934 156295648901140942) (.w4 125751031134753370 160236341450448658 269586707186388210 41452071752106218))))) (.seq (.seq (.seq (.w4 43980480196188174 157979168561497610 291541823884433434 165445067352116990) (.w4 156434758576967410 117166912061212171 113791527310921042 43839738398311946)) (.seq (.w4 41448180512788874 215966729061601734 156151806251962818 165300954075043906) (.seq (.w4 134617136537997918 267058281304623802 135182195182210814 219904668720501334) (.w4 132652785907339722 54255634428829166 195561859159754290 35398933731675894)))) (.seq (.seq (.w4 67069189324741018 58200086154512658 65518963990791814 203860908579293014) (.seq (.w4 162345595677248962 134620370596073922 156151806251962850 165300954075043906) (.w4 96618014634352038 88739107700674298 165159568018179990 160236341450448658))) (.seq (.w4 269586707186388210 58620026651053559 232014461974549014 160658553961123486) (.seq (.w4 160797470415196678 135186430106344454 269587424364662006 166816812294278386) (.w4 85502995655101034 162345595739119538 264521025103663554 132653309930179830)))))) (.seq (.seq (.seq (.seq (.w4 134904585655750210 134618356232691806 285525304970780070 265223784765135945) (.w4 203860268424562962 68758760827196078 134898302194884370 267053492380442718)) (.seq (.w4 285490013077704130 132653309910522886 264521025102877130 116746700980949590) (.seq (.w4 190320767446486786 113230531490153358 55951649431293686 58757912211948402) (.w4 195134625757725918 7536235348301474 76781012361610230 46513986901315138)))) (.seq (.seq (.w4 96618014682061830 156434487993899074 267055974935630426 134900990985441730) (.seq (.w4 269591556123201282 20447165819981042 52424725397570142 31178174972757214) (.w4 253404605915268390 130678861800610966 116462975312270598 284785883366888362))) (.seq (.w4 168117172781521258 96902852604924662 73256725388004474 58618957103040582) (.seq (.w4 60167288525621062 7960182980155042 162486384700099814 264521158243586574) (.w4 291541823999642870 2471446693879278 134620297542442090 135183402269348438))))) (.seq (.seq (.seq (.w4 267055974905089266 16537149879062978 134475591408222210 254808751091027486) (.w4 91555734310425266 81703203862546982 58618957136202310 203860350035625814)) (.seq (.w4 116746701085674946 267055974936154738 284509729860686274 255939663221820658) (.seq (.w4 86065082414730534 2466924070378990 132650127367802626 58620520633375851) (.w4 232007933624262554 88320584460601478 118434043164561054 161082282556068442)))) (.seq (.seq (.w4 156156783998606686 160234533351525622 246893780316656090 109993552061073246) (.seq (.w4 160234584847619710 111959697942581770 91974738300831354 160799660778784374) (.w4 116603352087204310 162344268470193395 51722346750644746 41592749068584158))) (.seq (.w4 201891511321564978 156715301668588406 133631458588429574 133529732345565662) (.seq (.w4 51585110737880493 43276779817075926 188096892331689162 203022337555762818) (.w4 267053458083223802 69737699772666214 5294782483334 0)))))))
def a26 : List (Nat × Nat) := [(1173,1204297),(828,360714500778415326258781321367179768093001709717397651),(1154,17636231371931952726163),(948,24608494823245895218464655801025772051602291698044609491484704),(1232,3434272509735723419688987517399858190464114240439102554795081659124080094352182817571503831203044943273649674169785489234484170232527341361559765017)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 37 then (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b84f6c9ed13d927b04f5c9eb0c8118f631e46348c5b172e2d4c5428a84150029d05380a64133a24b44310825104620843e507c30e301c5037806b90d301a50343065e0cb217bc2bc85380a2e0f2c1e3836b else 0x286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f1) else (if page < 3 then 0x28e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431 else 0x296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca391471)) else (if page < 6 then (if page < 5 then 0x29e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1 else 0x2a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f1) else (if page < 7 then 0x2ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca991531 else (if page < 8 then 0x2b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab91571 else 0x2be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b1)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f1 else 0x2ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb191631) else (if page < 12 then 0x2d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb391671 else 0x2de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b2)) else (if page < 15 then (if page < 14 then 0x2e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f2 else 0x2ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b999732) else (if page < 16 then 0x2f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb99772 else (if page < 17 then 0x2fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b2 else 0x306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f2))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x30e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832 else 0x316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c399872) else (if page < 21 then 0x31e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2 else 0x326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f2)) else (if page < 24 then (if page < 23 then 0x32e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932 else 0x336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb99972) else (if page < 25 then 0x33e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2 else (if page < 26 then 0x346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f3 else 0x34e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x35646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a73 else 0x35e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab3) else (if page < 30 then 0x36646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af3 else (if page < 31 then 0x36e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b33 else 0x37666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b74))) else (if page < 34 then (if page < 33 then 0x37e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb4 else 0x386870cce191c31386070bce169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf4) else (if page < 35 then 0x38e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35 else (if page < 36 then 0x396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c75 else 0x39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a87348e689cd0399e7338e669ccb39947324e641cc7398a7310e619cc239827300e5f9cbd397872ece5d1cb9397072dce5b1cb5)))))) else (if page < 55 then (if page < 46 then (if page < 41 then (if page < 39 then (if page < 38 then 0x3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa else 0x3af675e8ebc9d783aee75d8eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b) else (if page < 40 then 0x3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c else 0x3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc87788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc)) else (if page < 43 then (if page < 42 then 0x3c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff else 0x3cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e40) else (if page < 44 then 0x3d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e80 else (if page < 45 then 0x3dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec0 else 0x3e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f00)))) else (if page < 50 then (if page < 48 then (if page < 47 then 0x3f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f41 else 0x3f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f82) else (if page < 49 then 0x40068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc3 else 0x40868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a004)) else (if page < 52 then (if page < 51 then 0x4108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206940d0819d033206540c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a044 else 0x418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413c827504e209b4134826504c2097412c825504a20914120823d047208d4118822d04520894110821d0432085) else (if page < 53 then 0x420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8 else (if page < 54 then 0x428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c42168429084a108 else 0x431686290c4a188430c86150c22183430486050c0217e42fa85ed0bd217942f085d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148))))) else (if page < 64 then (if page < 59 then (if page < 57 then (if page < 56 then 0x439e87390e6a1cc439687290e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a1433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c else 0x4428884d108a210441e8839106a20c44168829104a208440c8811101a202440288010ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0) else (if page < 58 then 0x44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a242448288fd11f223d447888ed11ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a21f443c887510e221b4434886510c2215 else 0x453e8a7914ea29c45368a6914ca297452c8a5514a229345248a45147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139227144dc89b5136226b44d489a5134226744cc8995132226344c4898112fa25e44ba897112da25a)) else (if page < 61 then (if page < 60 then 0x45c88b8d17122e045be8b7916ea2dc45b68b6116ba2d645aa8b51169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c645888b0d16122c145808afd15f22bd45788aed15d22b9456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0 else 0x465a8cb1195a32a46528ca1193a32546448c8518f231d46388c6d18ca318462e8c5918aa31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e5) else (if page < 62 then 0x46e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234246828d0119fa33d46788ce919c2337466c8cd1199a33246628cc1197a32e else (if page < 63 then 0x47668ec91d8a3b0475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba2373 else 0x47f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d347a48f451e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b4)))) else (if page < 69 then (if page < 66 then (if page < 65 then 0x487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a4054808900d201240148008ffd1ff23fd47f88fed1fd23f9 else 0x48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a) else (if page < 67 then 0x4982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c125724ad495892ad25424a449469289250a4a0493e927924e249a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a else (if page < 68 then 0x4a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c2 else 0x4a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a502))) else (if page < 71 then (if page < 70 then 0x4b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a542 else 0x4b9697252e425c74b8c97152e225c34b8497052e025bf4b7c96f52dda5b94b7096dd2d9a5b24b6296c12d7a5ae4b5a96b12d425a74b4c96952d225a34b4496852cfa59e4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a582) else (if page < 72 then 0x4c8c9915320a63f4c7898ed31ca6384c6e98d931aa6334c6298c1317a62e4c5a98ad31526254c44987d30f261c4c34986530c26174c2a9851309a6114c1c9835306260b4c10981130126014c0097f92fea5fc4bf697e52fc25f74bea97cd2f925ea4bd297952f125df4bba97712ec25d74baa97512e825cf else (if page < 73 then 0x5e36bc65606277f5952b72134d26994d2a9a51349a6924d229a3d347268c4d149a2534326854d089a0d34126814cfe99f533e267b4cf499e533c26774cec99d5339a6724ce299c1337266d4cd4999d33326654cc89989330a65f4cbc997532e265b4cb4996132ba6564caa9951329264f4c98992d3252647 else 0x15e82ab45704a8f15caacd654589ded38da96b5b40b3416d7ac945c8aa13578a2d9b528e9f3145829c95dc49e314bfabc74ee2a87d771a7ce596aa61d6db299c582ab00d495284a5c109f59725293e50b0b4a93d4abcc5772b7854c7284f5dfeb7554d52c2f5d46b5596e22f01)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9984 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9984)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 58, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4730) : wantedMask i=outRhs i := by
  by_cases he0_37 : i<2368
  · by_cases he0_18 : i<1152
    · by_cases he0_9 : i<576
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
            · by_cases he7_8 : i<512
              · have h := outPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_13 : i<832
        · by_cases he9_11 : i<704
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
        · by_cases he13_15 : i<960
          · by_cases he13_14 : i<896
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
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
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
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
      · by_cases he27_32 : i<2048
        · by_cases he27_29 : i<1856
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · by_cases he30_31 : i<1984
              · have h := outPg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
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
  · by_cases he37_55 : i<3520
    · by_cases he37_46 : i<2944
      · by_cases he37_41 : i<2624
        · by_cases he37_39 : i<2496
          · by_cases he37_38 : i<2432
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
        · by_cases he41_43 : i<2752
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
      · by_cases he46_50 : i<3200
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
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
          · by_cases he52_53 : i<3392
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
    · by_cases he55_64 : i<4096
      · by_cases he55_59 : i<3776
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
            · by_cases he62_63 : i<4032
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
      · by_cases he64_69 : i<4416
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
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
          · by_cases he71_72 : i<4608
            · have h := outPg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases he72_73 : i<4672
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2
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
