import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3440ce03300c603140c402f80bc02c40af02b80ac02ac0a702940a402880a1026809502500930248091024008d022c08a02240880218062017005b0168057012c04a01240470118044010c04200fc03e00f403c00ec03000b802d00b002b00a00270094024006c01a00640180058014 else (if page < 2 then 0x5901630584160057c15e057415c055c150053414b05141440508141050013f04f413c04ec13a04e413804dc13604d413404cc13104c012f04b812d04b012a04981250490123047410c042c10a04241080410103040410003fc0f503a00e703980dd036c0da03640d8035c0d503500d2 else 0x7fc1fe07f41fc07ec1fa07e41f807dc1f407cc1f207c41f007b81ed07ac1ea07a41e5078c1e207741da072c1ca07241c8071c1c607081c006fc1bd06b41a606941a3068819a0664197065819506501930648191063818d063018b06181850610181060017d05d017305b816c05ac169)) else (if page < 4 then 0xaa02a70a982a50a902a30a882a00a7c29e0a742980a5c2950a5028e0a1427c09e027609c026f09b826c09ac26a09a42680994264098c262097c25e096c2590960255093824a091824408ec23a08e423808dc23508d023308c822f08ac227088021c086c2190860211080c2020804200 else (if page < 5 then 0xcc43300cbc3280c9c3250c903170c503130c143040c0c3020c043000bf82fd0bf02fb0be82f90bdc2f40bc42ee0ba82e80b982e50b7c2db0b5c2d50b502d30b482d10b402cf0b382cd0b302cb0b282c90b202c70b182c50b102bd0ad82b50ad02b20ac42b00abc2ae0ab42ac0aa82a9 else 0xf4c3d20f403cf0f383cd0f303cb0f243c80f1c3c50f103c30f083c10f003bd0ef03ba0ee43b70ed83b50ed03b30ec03ad0eb03aa0ea439e0e683990e543940e2c38a0e243880e1c3860dd43720db836d0db036b0d9c3660d8c3620d843600d7c3520d443500d3c34e0d343370ccc332))) else (if page < 9 then (if page < 7 then 0x11e447811d447411c8463117c45c11604531144450113c44e113044b11284491120442110443b10e843910e043710d443410cc43210c443010bc42d10b042b108041e107041b105c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f20fc03eb0fa03de0f643d80f5c3d6 else (if page < 8 then 0x143c50e143450c142c50a1424508141850213fc4fe13e84f413b84ed13b04eb13a84e913a04e713984e4138c4e213784d313444cb13244c213044c012fc4be12f44bc12ec4ba12e44b812d84b512cc4b212c04af12b44ac12ac4a8125848e123448b1224488120c47e11f447c11ec47a else 0x17445d017385cd172c5c917205c4170c5c217045bb16d45b416cc5b216c45a91654591164058f163858c1614581160057f15e457815dc57615d457415b456b15a8552154054e153454014f853c14e853814bc529148c521148051f147851d147051b1468519146051714545131448511)) else (if page < 10 then 0x19686591960657195865519506531948651193c64c192c64a1920641190063818cc63218c463018bc62e18a4628189c6251888621186c61a18606161854611184060d183060b18286081818605180c60218005fd17e85f917dc5f617d45f417cc5f217b45ea179c5df17785d817545d2 else (if page < 11 then 0x1ca87291ca07271c987251c907221c847201c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c447101c3c70e1c3070b1c287071bf06f01bbc6ee1bb46ec1bac6e91ba06e51b7c6dd1ad86b51ad06b31ac86b11ac06ab1aa867119a4668199866519906631984660197c65d else 0x1f647d81f5c7d61f547d41f4c7d21f447d01f387cd1f307cb1f287c91f207c71f187c51f107c31ef87bd1ee87b91ed07971e587951e507931e487911e4078f1e3878b1e287861e0c7821e0077f1df87761dd076a1d907631d887611d8075f1d647571d5873b1cd47331cc872f1cb472c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x223488c222c88a221c885220c88121cc87121c086f2188861218085f213c848211c846211483920e083720d883520d082b20a4828209c8262094824208c822208081f204480e201c7ff1ff47fb1fe87f91fe07f71fd47f41fcc7f21fc47f01fb87ed1fac7e51f887e11f747dc1f6c7da else (if page < 14 then 0x257495c256c95a250093e24f493b24e092b247891d247091b2468919246091724589152450913244890123e88f823cc8f223c48f023bc8ed23b08eb23a88e823848db23688d923608d723508d323488d023388cd23308cb22f48bc22ec8ba22d88ad22b08ab22a88a922a0897224488e else 0x28189f527c89ed27b09eb27a89e5278c9e027749dc27689d927609d727589d527509d027349c226f09bb26e49b826dc9b626d49b026b89ad26b09ab26a89a5268099e267499c266c99a26609972654994264498d262898125f497c25ec97a25cc96f25b896d25a496725989652590960)) else (if page < 16 then 0x29cca7229c4a7029bca6e29b0a6b29a8a682990a632988a612980a5f2978a5c296ca5a2960a532948a4f2934a48291ca462914a442908a412900a3f28f8a3d28f0a3a28e4a3828dca3628d4a3428cca3228c4a3028bca2e28a4a282884a162848a112840a0f2838a0d2830a0a2820a07 else (if page < 17 then 0x34d4d3334bcd2b34a4d273494d233484d1f3474d1b3464d123338ccc3318cc23300cbe32f0cb532ccca93284af02bb8aec2ba0ae42b88ae02b78adc2b68ad82b58ad42b48ac12ae4a8f2a38a8d2a30a8b2a28a892a1ca862a14a832a00a7f29f8a7d29f0a7a29e4a7829dca7629d4a74 else 0x39d8e7239b8e6c39a8e683998e5e3968e583958e543938e4c3920e443908e4038f8e3c38e4e3738d4e3138b4e2b38a4e273894e21387ce1d386ce17384ce113834e0b3824e073814e0337ecdf737d4df337c4def37a8de83680d9e3670d983650d923640d8e3630d883618d843608d37))) else (if page < 21 then (if page < 19 then 0x443110a442110643fd0fe43f50f443c90f043a10e643910e043790dc43690d1433d0cd431d0c5430d0bf42f50ba42e10b642cd0b042b90ad42a90a9429d0a64294ed43b48ed03b20ec43ad8eb43ac8eae3aa8ea83a98ea23a78e9c3a68e983a50e903a38e8c3a20e8039f8e7c39e8e78 else (if page < 20 then 0x48011ff47f91fc47d91f247c51f047b91ec47a11e347851e0477d1dd47611d5474d1d1473d1c9471d1c5470d1bc46e51b846d51af46a91a54681199465d18b462517e45f117545b116b457d15d4571158453914d452d149450113e44d113344c913144b512644911234465117445910d else 0x4b412cb4b252c64b112c34b092c04ae52b74ad12b14abd2ad4a9d2a54a8d2a24a8529c4a612974a552934a3528a4a1d2864a1528349f127649d127249992644989258494d2524945250493d24e49192434909241490123a48e523848dd223488521f48752134845210483d20d4821202)) else (if page < 23 then (if page < 22 then 0x4d993624d8135c4d613564d553534d3934b4d293484d153444d0d33f4cf533b4cd93344cc93304cb932c4ca93284c993224c8131f4c7931d4c713184c593144c493104c293094c213064c113024bfd2fc4be92f94be12f74bd52ef4bad2e94b9d2e54b8d2e14b692d94b5d2d44b4d2d2 else 0x506941750594155051413504540f503940c502d40a5025408501d4065015404500d40250054004ff13fa4fe53f84fdd3f64fd53f44fcd3f24fc53ef4fb93ed4fb13eb4fa93e94f953e44f8d3e24f853ba4ed93b14ead3a44e713944e4d38d4e293884dfd37d4ded3734dc93704da9367) else (if page < 24 then 0x52954a4528d4a252854a0527d49e527549c526d49a5265498525d496525549452494915229488521d486521548351bd46e51b14695195464517945d516d45a5165458515d4545149451514144c510143e50f543c50ed43a50e542e50b542a50a142750994255089421507941d507141b else 0x54ed53954e1535548d522547951c5469518545d515545150d541550254014ff53dd4f553b94e853994e553914e353894e153814df53794dd536d4da53654d8535d4d653414cd53314cb53254c8531d4c553054bb52e94b952e14b752d94b552d14b352c94b052b94ac52ad4a8529d4a6))))) else (if page < 37 then (if page < 31 then (if page < 28 then (if page < 26 then 0x583160b582960457fd5fd57f15fb57e95f957e15f457b15e957955e457795db57695d9575d5d357255c8571d5c657095c056f95bc56ed5b956d55b356b55ac56955a05675595563d5895621587561958255e957655ad56a5599560557155b55695595559555555154955195455511541 else (if page < 27 then 0x5bcd6ec5ba56e35b456d05b3d6cd5b2d6ca5b156c35af16b85add6b45aad6aa5a956a35a8969e5a616975a596925a456905a3168b5a196855a1167e59f167559d1673597565c595d655593964d592d64a590163f589d626587961d587161b5869619585961558516135845610583d60e else 0x5f857dd5f657d25f3d7c35f097b25eb97a95e9d7a35e7579b5e657985e597945e2d7885e1d7845e0d7825e057735dc976f5db976d5db176b5d957555d497505d3574b5d257435d0573d5ce17345cc572e5cb572b5ca97285c897205c7d71b5c617175c597135c4570a5bfd6fe5bf56f9)) else (if page < 29 then 0x628589a6265896624d892624188f623988d623188b622988861f187861d987461cd87261c586f61b186b61a18656191863618985e6155853613184b61298496111843610983e60f183b60e983960dd83460cd83260b582c609d826608181e606181660458075ff97fc5fdd7f15fc17ee else (if page < 30 then 0x646d918645d9146449911644190e643590a642590364018ff63f98fd63f18fb63e98f963e18f663d58ed63a58e8639d8e663958e363858df63698d963598d4634d8d163418cf63398cd632d8c963098c163018bd62e58b862dd8b662d58b362c58af62b98ac62a98a962a18a762998a3 else 0x669199f667999c66699976655994664998d6615984660d98065ed97765d997265c597065bd96c65ad96a65a5968659d95f6579958654d952653594c651d945650593f64f593c64ed93964dd93664d593464cd93264c593064bd92e64b592c64ad929649d924648d9226485920647991d))) else (if page < 34 then (if page < 32 then 0x69f5a7a69d9a7369c9a7069b9a62697da5d6971a5b6961a5768f1a3a68e5a3868d9a3568c5a2f68b5a276899a1f6871a146845a096821a066811a0167f19f767cd9f167b59eb67959e467419cd67319cb67299c967199c467019bf66f99bc66e99b866d99b266b59ac66ad9aa669d9a6 else (if page < 33 then 0x6d35b4a6d21b446d01b3b6ce1b376cc5b2f6cb9b2c6ca9b286c85b1f6c6db156c51b126c45b066c0daff6bf9af46bc9af06bbdaee6bb1ae46b85ae06b71ad86b59ad46b49ad16b39acb6b19ac36b01abf6aedaba6ac9ab16ac1aac6aa9aa96a8da9c6a69a966a3da8c6a15a846a0da82 else 0x71adc6a71a5c65718dc5d7169c4d7129c4970f1c3970ddc3670b9c2c709dc25707dc1e706dc146ff5bf86fd9bf16fb5be76f75bd76f1dbc06efdbbc6eadb9e6e71b986e5db956e51b926e41b8f6e35b8c6e21b876e19b856e0db7f6de9b706dbdb6c6da5b616d65b586d55b536d3db4e)) else (if page < 35 then 0x7475d1b745dd167455d127445d10743dd0b7429d097421d047405d0073fdcfe73f5cf973ddcf673d5cf473cdcee73b5cec73a9ce5738dce27375cdc736dcda7365cd87359cd4734dcd27345cd07339ccd7325cbc72e9cb972ddcb172adca17271c9b7261c92723dc8a7219c827205c7b else (if page < 36 then 0x7815e0077f9dfb77d1ded77a9de87795de0776ddd47749dca7725dc4770ddbf76f9dbd76e1db776d9db576d1db376b1da77691da37659d8675fdd7a75e5d7875ddd7675d1d7075bdd6e75add6a75a1d677595d607579d5d7555d4e7535d487511d427501d3f74edd3a74e5d28749dd24 else 0x7b89ee07b69ed27b45ed07b3dece7b35eca7aedeba7ad9eb57ac5eae7ab1eab7aa9ea77a99ea57a91ea07a7de9a7a51e8d7a2de887a05e7979dde7579d1e7379c5e6b799de65796de55792de47790de3d78e5e3778d1e3378c1e2c78ade277885e1a7865e18785de157841e0f7829e06)))) else (if page < 43 then (if page < 40 then (if page < 38 then 0x7ef1fb57ec1faf7eb1fa97e99fa07e7df9c7e65f8f7e39f8c7e25f827e05f7f7df5f7c7dd9f747dc1f6f7da1f657d81f5c7d69f597d61f567d51f517d41f4f7d39f4b7d29f487ce9f387cddf367cb9f2c7c85f1e7c75f1b7c61f157c51f137c41f0b7c09efe7be9ef67bd1ef37bb1eeb else (if page < 39 then 0x819a0658192063818a05f817205a815a0558152053814604e813604b812a04480f203b80e203780da03580d203080be02e80b602b80aa028809e023807a01c806e01a80660188056012804601080120017ff5ff97fddff67fcdff17fc1fed7f89fdc7f65fd87f5dfd47f4dfc37f01fbd else 0x841a105840e10284060fe83f20fb83ea0f883ce0f283c60ec83ae0ea83720d9835a0d483420cf833a0cd832e0ca83260c8831e0c683160bf82fa0bc82ee0ba82e60b382ba0ab829e0a6828609f826a0978256094824e091824208f823a088821a085820a08081f607c81e206d81a6067)) else (if page < 41 then 0x863a18c8626188861a183860617d85ee17a85e217685ce16e85ae169859a1658592162858215f857615b8566158855e1558552153854a150853e143850a14084fe13b84e213784da13484ce13184be12e84b612c84ae128849a124848e122847e11d847211b8466114844a10d8432107 else (if page < 42 then 0x888e221887a21d887221b88662168852213883e20e883620b882a2098822207881a20387fa1fd87f21f887de1f587c61ee87aa1e987a21e7878a1e187821df876a1d687461c887161c186fe1ba86e61b586ce1b186c21af86b21ab86aa1a1868219f867a19b866a198865e192864618f else 0x8b622d48b4a2d18b322c88afa2ae8ab22a78a9a2a38a7629c8a562938a462878a1228089fa27d89e627889da27589ce27289c226f89b6268899a265898a25c896e25a89622558952253894a24f893624b891e246891624288f623a88e623788d223388ca22e88b622a88a6228889e226))) else (if page < 46 then (if page < 44 then 0x8ece3b28ec23ae8eb23ab8eaa3a98ea23a78e9a3a58e8239f8e7a3968e563948e4a38f8e1a3858e123818e0237c8de63788dce36d8da63678d8635b8d6a3598d623548d4a3508d3e34d8d3234b8d1a3438d0a3418cf63328c4e30e8c3230b8c162ff8bf22f48bc62e88b9a2df8b762d9 else (if page < 45 then 0x90e242e90a24279092423908a41f907a41d906e418905e415904e410903e40e903640b9026408901640490023ff8ff63fb8fe63f88fda3f58fce3f08fbe3ee8fb63eb8faa3e98f9e3e68f823df8f763dc8f663d58f523d28f3a3cc8f2a3c98f223c78f1a3c48f0e3c08efa3bb8ee23b7 else 0x93fa4f793da4f093ba4ed93ae4ea93a24e6937e4dc93624d4934e4cf93324c892f24b992de4b692d64b392ca4a9929e4a2928649a924e4929242489921e48691fa47b91e247691ca47191a646591924639172457915a453914644d912e44a91224469116444910a43f90fa43d90ee439)) else (if page < 48 then (if page < 47 then 0x96ba5ad96ae5aa969e5a5968a59f9672599965e5969656593964a591963e58c961a57e95d257395ca57095be56e95b656c95ae56a95a2567959655e9566558955e556954e547950a54194fa53d94f253a94e253694d652f94b252994a25279496520947e51e946a515943e50a941e502 else 0x9ada6b59aca6b19ac26a99a966a09a7e69c9a6e6959a4e6929a4268f9a3268b9a2a6899a1668199fe67699b265f997665c996e654993e630988e6219862617985a615981660398025ed97a65e197825df976a5d597525d3974a5d1973e5cd972a5c297065be96f25bb96ea5b896c65af) else (if page < 49 then 0x9f6a7cb9efe7bd9ee27b49eca7af9e8679b9e2e7889e1e7869e0677e9df67799dca7719dbe7699d8a7589d1673d9cea7369cd67349cce7259c927239c867209c7e71b9c6a7169c567149c4e7129c3670c9c2a7099c227039c026fe9bf66f29b966e39b5e6d09b3a6cd9b1e6c29af26b7 else 0x28c4a28e88ca1e285fa17685ca16e85aa166858a15e852a14284fa136849a122846a116844a10a841a0fe83ea0ca831a0ba82ba0a2825a092819a052812a04680f9ff67fa9fe67f69fba7ed9f8e7e29f827df9f7a7db))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3185 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 49, refAt (3136+i.val)<10437 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3185) : refAt i<10437 := by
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
  · by_cases he25_37 : i<2368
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
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
    · by_cases he37_43 : i<2752
      · by_cases he37_40 : i<2560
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
        · by_cases he40_41 : i<2624
          · have h := inPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
          · have h := inPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5383, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<3185) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5383, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117869933693055425 212449941164201830 76639613442789526 74664104596277954) (.w4 447768321623929190 148836098216374718 148977179240240966 448227127491768726)) (.seq (.w4 149536972372642441 117869933657010626 447768321623922534 444807315395123002) (.w4 203301703782569954 214558838825881734 96902126982860938 447804915027227054))) (.seq (.seq (.w4 142921786386881865 52851194175205827 147566566190161894 148415994511699406) (.w4 209353394297055814 143064018494108014 149406512761870014 444807547543684758)) (.seq (.w4 393292395120626334 448180810512011298 447477801727758390 203301866984642450) (.w4 214558838825881734 285603169768771722 337281894255758346 110835301260928750)))) (.seq (.seq (.seq (.w4 71576632996858946 393292390825526238 448180810512011298 59325410866696346) (.w4 447629255159517238 209072018326751938 445940306295854910 220049628316635262)) (.seq (.w4 148836106884552338 215405273743955782 447514390553104522 266074957119432753) (.w4 212166254498487026 127592141839610210 393292395120624946 212449717994852386))) (.seq (.seq (.w4 209633031022516194 446634965718339714 74805923253170378 46799778697520826) (.w4 209642166298161582 446634965718339714 110692583751845171 146870914393116826)) (.seq (.w4 46799774370833002 393292395120625278 74664444129906722 209494140378493378) (.seq (.w4 207531014123231126 61433277508556770 299151187485590110 148695553939805850) (.w4 446634965719128018 83530887321989506 309978800039201866 48624817313623450)))))) (.seq (.seq (.seq (.seq (.w4 105072473054194602 212449631926163346 203301867201442146 299138182244009206) (.w4 148695553939805850 446634965719128018 267476116383576450 73395882359063574)) (.seq (.w4 369229355536941990 330948582934252354 224691753183678558 137438728253409738) (.w4 74804356695656926 148411059540271970 410752519798853710 493146020578942))) (.seq (.seq (.w4 145315178682320230 208790448641742642 207531014123229138 219627415851569278) (.w4 310257156920776522 203585905878828754 71676977027050 148695553939812150)) (.seq (.w4 74674867789961170 147990028252687842 110698080523890890 445516895475273826) (.w4 494370095693842 74955247689599922 210766365438183274 212308877202238946)))) (.seq (.seq (.seq (.w4 148562006502348694 209775928890438026 21331197782857362 203585906275717230) (.w4 214558838825881734 445940362071316458 439456645081927734 53129886131593835)) (.seq (.w4 39067188207484942 309978808837146634 212306957329698966 446212740361826670) (.w4 61433277508556770 299151187485590110 148695553939805850 446634965719128018))) (.seq (.seq (.w4 24706220912128386 434575440417062918 148412184846998853 34973285598571782) (.w4 298859271306020482 117869684529376666 149546193745292178 208929360626528318)) (.seq (.w4 445236618854078354 219627415851569278 310257156920776522 447479360403736274) (.seq (.w4 209633031022780726 148977205071384706 46799585422684566 147540685822960234) (.w4 46948328642649682 220049628315326258 61441381964126322 203585905996792414))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214558838825881734 445940362071316458 145325035335519678 144052861796135271) (.w4 634081076652790 117869933665792358 148554902347519846 310262194932625802)) (.seq (.w4 447479360403736274 209633031022780726 148977205071384706 46799585422684566) (.w4 439465419689763434 93944612313674087 106898894974421066 386962120270224706))) (.seq (.seq (.w4 48624817282286250 444807208240360362 203301867202351230 147986119750394482) (.w4 148836106884559278 215405273743955782 143214003421384842 439465419849663794)) (.seq (.w4 2187751480143331 2464381421822254 398216729934632642 149534773438251710) (.w4 309975746312613346 446212740366276402 310257156920776674 447479360403736274)))) (.seq (.seq (.seq (.w4 209633031022780726 148977205071384706 407901886780354966 61434136349057306) (.w4 392561139381240414 67917647475839054 352601841544602 393292395165319182)) (.seq (.w4 59041251307624418 408917330782290658 148421281730072674 208925534115794942) (.w4 149534373818861266 210757985917012914 47085789074886690 149117573034346126))) (.seq (.seq (.w4 447479360672834154 148836467572810038 445940349186021190 219627252424978798) (.w4 446634965718339714 148373230873548694 147575624313932874 23996495934455814)) (.seq (.w4 210757985917012914 298156932815327266 309978868675446074 147994937318244958) (.seq (.w4 212449717825122734 446212740583207266 203301703782569954 203585906274272502) (.w4 214558838825881734 439466437606971370 58346407380431279 59467792953050462)))))) (.seq (.seq (.seq (.seq (.w4 344314267430068843 298822309914292022 58347829014632190 215123730103862622) (.w4 215404938876622482 149542353986429211 211860335438582 147564693346263322)) (.seq (.w4 208929167321280242 215130868283289954 445928546497135862 299151187485458530) (.w4 148695553939805850 446634965719128018 23433475808276682 3460444447375378))) (.seq (.seq (.w4 266065834889096455 325042002081157274 3461677123973474 203585906275717226) (.w4 214558838825881734 147999099223087082 22836271728886478 59470318722811882)) (.seq (.w4 775848654241890 344326005576374950 148409294370047006 208937177549188830) (.seq (.w4 148561993335904146 21041618361594250 147844837159274138 148836106884559278) (.w4 215405273743955782 244075603430150282 142219791229062210 58476493245983458))))) (.seq (.seq (.seq (.w4 149535065289195598 259594731943570346 74804253638994798 149114167169583674) (.w4 143201195437920358 208925572547937758 209353394297313170 148561993401046850)) (.seq (.w4 220331266286891402 59462230969357970 447479356092133762 209633031022780726) (.w4 148977205071384706 74664047578427798 95072681041267246 209071923554091754))) (.seq (.seq (.w4 220478892840785726 141525200527497334 203585905863238258 214558838825881734) (.w4 52895741466974186 393291609207539033 291260623890743934 219627333941275066)) (.seq (.w4 235208347088131914 62712018153443290 99719402028470414 52847745138363042) (.seq (.w4 207531014123228226 59462231117083018 4583436758745186 309974324603717222) (.w4 4613664630315026 0 0 0))))))))
def a0 : List (Nat × Nat) := [(3184,163213693430008822111690896),(3087,2609360072441897508437273589578896865224900622),(2531,179610697597003668406655793338787400068434294395224075),(3179,95118695727120),(2202,86071650611011598292946655185041989643),(334,28580937475519195259334960125644718092),(2118,86070819027266088159049807922504777740),(2881,15712681499742178256415256231880919313165616005131),(2999,28580572322821082423627347549145382923),(179,734165911480696846),(375,7010496913917016670223),(190,49510609448122461735068305613709011382324053753868),(32,1250666784486284778581562409569903574837400188005317214219)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203585906275713153 209633030874798058 148977196481450114 393255867912368534) (.w4 48204365773743870 22870556969861138 58161179088721554 395695236457629674)) (.seq (.w4 111115629482545270 35396889239029214 310262409480704122 207531014123225806) (.w4 203301867202351230 445928546497135862 299151187485458530 148695553939805850))) (.seq (.seq (.w4 446634965719128018 74664048713970031 143201195654713446 446212740363261754) (.w4 214558838835845242 147989929745911914 148984240442640082 206544355705991574)) (.seq (.w4 37094836145564342 147567785851293846 149538097913343710 445229656716543690) (.w4 147845373670260834 203578140836704686 214558838825881734 446634965718865898)))) (.seq (.seq (.seq (.w4 142510315979214974 444849427549073762 48215137701014441 203296000230490114) (.w4 165443877698834559 179234644124181450 213011727154615294 184160597877920822)) (.seq (.w4 186834700353344638 177405361641428182 176279521862948114 175294415277987142) (.w4 174731512568550774 174027876665726370 175998210092111322 370210540809164026))) (.seq (.seq (.w4 17521970091338622 352017713136406 45670717278322690 142221535103102134) (.w4 197531458160498490 222300942568592894 212167719082077094 144614317160207762)) (.seq (.w4 185708852018878578 266070425990273134 208790981089496510 74946820783544114) (.seq (.w4 209773661143633174 439459290898307170 165863397230805523 416939248332639654) (.w4 172338331019837970 170367946051621654 168538298571625182 266632289313952426)))))) (.seq (.seq (.seq (.seq (.w4 74951532371841686 74664834678984126 208929236228314982 166708655423690646) (.w4 201049989818290810 144614141056455282 220190202385602658 439466222967660154)) (.seq (.w4 2185771413050015 492591949218094 167700719706768738 22598874652541966) (.w4 14848301228556926 422576684867977670 444807207960647314 422605882085412830))) (.seq (.seq (.w4 75086381425699409 322362591042407350 161641843809915118 209212652471128646) (.w4 167737312977950526 105071936117477133 322363295278108010 163471590061052346)) (.seq (.w4 167695114879570482 154146422619445054 373627775828166970 161641659050561825) (.w4 142225731378550598 143905209306254698 120862679685342778 14848279806943557)))) (.seq (.seq (.seq (.w4 43984805180020390 633634760622254 120823831707058178 61433779886829290) (.w4 444807208025790490 208368180347473978 231701987105249062 258891452508341966)) (.seq (.w4 222020167570236434 10067766477000998 344318656997822498 403001864845070578) (.w4 2323639961977486 5559304736276486 163335916430630282 444807311099762502))) (.seq (.seq (.w4 208508947900600286 393690488531915254 44261946900682478 164035729952937978) (.w4 201197135497735590 422605856356112178 323630121636928089 175579704432993302)) (.seq (.w4 174871674531681158 177123444281643870 178530784806507330 180219604603573034) (.seq (.w4 181626949423928078 182189869342462702 183597214132933334 183878663341281978) (.w4 115198743330755234 74951532362665374 184720292168797630 185564656986428298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152637926121869274 165020394145127982 50319946395625762 186974857984017822) (.w4 393291596277294650 17381782213956230 188804415158420826 187115556682399750)) (.seq (.w4 164037142797816990 166568119610835106 219627565955225498 214420506529306438) (.w4 271417230789908418 212308142878036470 444807315395254074 174591183073382366))) (.seq (.seq (.w4 166991401862895422 6091993833215794 389209676539823674 166991603727406682) (.w4 191760649889197802 194997715203855718 207383047984846226 195840576999987082)) (.seq (.w4 196687114842871210 199219981592761838 198129682851502254 164031263002012577) (.w4 163326025082798082 370782042225711426 392980281334765358 44122922934933130)))) (.seq (.seq (.seq (.w4 209634697433224663 5566778131426362 250631856816062466 154323674904732693) (.w4 161641985538330862 444382809320363455 117027055128481122 152353328487796614)) (.seq (.w4 161501102025683254 266071035883755334 16256311662937250 4863009213972902) (.w4 5559828780757190 207803263510189966 42122031881721494 163890125960184910))) (.seq (.seq (.w4 5982312033353742 266068811036302582 89581694183080074 105204487461472766) (.w4 142506626289574930 89620993198338402 163893708136979601 238340132812293194)) (.seq (.w4 152353328422523166 202452004462596502 444807813647245690 278033305793269726) (.seq (.w4 222160900877653806 163859963819923734 258891443918407382 161500728310958578) (.w4 294179270054975302 163892582716606538 423553965956078882 266066955634934814)))))) (.seq (.seq (.seq (.seq (.w4 16268707252474090 4859796311441850 23292073650618542 222020167679935130) (.w4 209916859710902766 217094059235678022 82615978754422 250587558540023566)) (.seq (.w4 444813246733948502 207847497148602422 225680682325843229 86769014534242766) (.w4 107037343511677002 435061649129937162 325044862419275774 211808740512154))) (.seq (.seq (.w4 225538712073994402 289018006776780602 212314439115147394 95916960048027542) (.w4 117869933640485810 5671567800475182 36943739244971958 225503528904229306)) (.seq (.w4 401325440332923510 5699870426071414 217092036244734110 218085152993515790) (.seq (.w4 61577673427235170 154326775885010366 409335133071671758 225679110405951726) (.w4 444807487377708526 152747852633018450 161883973654490390 22175751671590166))))) (.seq (.seq (.seq (.w4 122941774678396306 289012449008357414 76635339903016566 74664834650409378) (.w4 56658777177784330 393013789316947338 203449133011775194 212449717825121650)) (.seq (.w4 225679187766874078 444807487377708526 409376888934832226 288727349221069261) (.w4 274376553399519638 23153853093447810 150945906280432922 391179859763597618))) (.seq (.seq (.w4 145313185862724786 393013789196485030 208931010238295566 142932493866833810) (.w4 395834289247721426 248474159615903754 206116328791408642 393021859477915202)) (.seq (.w4 270290059538897815 145324382568122378 71079935016974 266071804693912454) (.seq (.w4 4855896482451746 37096626820677794 142931411748721218 250589718908571706) (.w4 406807738287855190 409383743700801022 409382661421601309 0))))))))
def a1 : List (Nat × Nat) := [(328,50016341225345755240430888674937643019),(3160,10939924496),(1055,409722901146450386871279433869716145405963),(1191,21742134109754281134264210787824340761184414580764),(2654,60452305317397016602722332),(858,555855859255687497241143409639864422879193914419453408897187669261641737192964107),(1407,154162391346300058774124383457657238491217283246047244),(1403,34230927280785750561457547444278607876),(1397,18963730345414785351686),(1780,280419756284196868599681724729541018091526),(1391,37388675396615836177857472197124407324),(1476,1262929739776000405923757832774220451893403646441564520460),(1603,1605800673225994411579471283890940007799685131),(157,58989644639255457724265926696322170894),(3139,56997051423946267589843371499018963882192879615527477797959098081101318553611),(1765,11419185926185072962018764695190073192710867746820),(2908,10345914298262831861771988240274116312570656392530617096585228)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201191886993042801 198101589483132398 37091910253910070 88884694140361623) (.w4 105203563980328122 248477033113127862 2182056134773826 16268707252478278)) (.seq (.w4 10625828680040870 205687849971155110 161508261963040330 409341382369941266) (.w4 250589645896358158 198100429647058518 209494140375209778 406843549929248654))) (.seq (.seq (.w4 228077037869272509 411739838135078946 444807315397880890 74673174560216726) (.w4 212449717745820254 81725999778786 142222892270817242 322363613124698942)) (.seq (.w4 122659625501271022 129269670478416818 74664834700348934 209353493251038766) (.w4 142932493866833730 107035844399010358 416343580296417574 402021675830679490)))) (.seq (.seq (.seq (.w4 154466297765240338 228073434484641750 444807379818848862 220190455719858178) (.w4 139827679185801782 63402420177182090 402028637992060262 211808480570939)) (.seq (.w4 235114212812199718 401067784883998686 271419893502127365 142932493863562374) (.w4 69455300430633014 142927202470407358 22453992752716151 218077099767301702))) (.seq (.seq (.w4 72416367734860115 299571746314457122 10345676466882502 22870561264828438) (.w4 142925282612806270 72422517286994974 154461929927159422 5701523993199014)) (.seq (.w4 213997491046645766 226240548414888310 47503929812914418 203437493454182074) (.seq (.w4 273246770902012470 144895839385883170 406850468910411050 75095388011044289) (.w4 212305312326289482 10214163649894294 22869844374127874 350546260679656062)))))) (.seq (.seq (.seq (.seq (.w4 392456839549751893 154466555339932006 237080633651433514 273248317025229138) (.w4 220190202385602658 65344340446485898 429606214796904170 147286040159520734)) (.seq (.w4 383583776411030102 164734684381645338 309553675490498898 389777510110137702) (.w4 161785862820004894 202597792985845710 412021807105251438 65655990428566802))) (.seq (.seq (.w4 13299927094198274 403846229344584938 163332252742915734 273250116505906242) (.w4 45533016747049179 381190461517793594 268178181016588246 20479132433198754)) (.seq (.w4 209212652452250198 202597771455698750 209633494733757986 95774242584201290) (.seq (.w4 219627252577273934 439459290949685794 280144986808953671 213285994437338) (.w4 47368226183392470 412021368813585626 419786961931931734 20900150904299829))))) (.seq (.seq (.seq (.w4 413570682768561818 407372844193090258 95775758736501574 161780983767304270) (.w4 209353398595160030 164035944531433366 147151105188501318 106235030524987410)) (.seq (.w4 145734165634821277 437177719257105730 241897048642879918 280176107805286197) (.w4 408608924257169049 440580509093670754 397525425087381506 202733144454136918))) (.seq (.seq (.w4 72695403167946390 74805185851600147 244684692846482002 291264592393343034) (.w4 110416417327222038 266490804396036598 268177640111546166 209353398595169554)) (.seq (.w4 202737336539879318 389786048381257026 15133993857651274 15881562862194930) (.seq (.w4 142649734628713197 429321630599938054 145738082326622382 241835292305720642) (.w4 94796132437133458 118010675545970490 74946614754871974 143066136008396054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77234724357222754 42856409892728381 35404392659365802 110411942052172254) (.w4 257483996051479258 96759396304231830 203447934743808146 72695403328772218)) (.seq (.w4 52566987543220810 212314439115147454 271838055863228310 143065843965693986) (.w4 318427529006844051 86063476312181862 330530510601783690 82265037011626650))) (.seq (.seq (.w4 113225592283663886 117737871983052874 208928398608108834 212449709235050386) (.w4 209775928895410190 266491461612148850 85968832188716674 159948965150535393)) (.seq (.w4 82263873263313530 26541902610796730 159951323087573330 220190528861702426) (.seq (.w4 103098401893355706 26541903637713346 75086523172856442 103796412442413134) (.w4 86063252684742398 439457405356545838 395685293526256015 299144113737641166))))) (.seq (.seq (.seq (.w4 70863951949922402 152632428470145058 161782095827501462 144048150180737162) (.w4 203442252342302614 59886019782837570 52990638784060822 202737336536469798)) (.seq (.w4 350371016432922826 332215224414046226 159948669004487678 310546178229207794) (.w4 74946163641747754 20197528284498010 351845942233286 48210159732326414))) (.seq (.seq (.w4 393299095314433378 117735797579394362 13029928041515086 212449614684029346) (.w4 47364351884074582 446214471172034518 213991469298024554 203576882411280370)) (.seq (.w4 141802151705948362 32025473042678238 348963634270507486 165163841485345106) (.seq (.w4 78746668578832630 62841567046085142 6544561659380274 398080420366855022) (.w4 269587501899645654 214279356532461862 3870386572042550 212449717762195562)))))) (.seq (.seq (.seq (.seq (.w4 163332063801187926 59888768468981378 348963632871215062 215987521522550) (.w4 438475863766008826 144614050721640058 59885246740501026 101233658012173014)) (.seq (.w4 130115877559536786 209069802022177654 65481396838668098 393715140555114006) (.w4 63261507458631454 334051078036063998 273246714972279374 202737336474865678))) (.seq (.seq (.w4 387768638908204354 56377452331079434 418623661261129242 47364351753257630) (.w4 387777297432381094 396105671906756354 70903778707010 107464383500718670)) (.seq (.w4 22448151380166166 412009622393258626 203436819333586466 165016532649316898) (.seq (.w4 202740484649855858 74946155173544663 310549914673287766 73330220009026) (.w4 164875713857655122 143904603830815726 163332063632622206 62421437776467586))))) (.seq (.seq (.seq (.w4 112628318052091558 154467393114410774 350225697339805882 97052072610438066) (.w4 109849838255803090 414406192508111866 70383829069478 273248316916302486)) (.seq (.w4 146164065850036770 420220367045723890 217517916577665265 109141924741449254) (.w4 161789831425764138 420174913319409446 142641892076226290 25552038561124946))) (.seq (.seq (.w4 202737319238631842 164735057672609922 244675462931193987 127870713784111702) (.w4 92396448280414886 26952038910603658 209212755592941542 142923946836170558)) (.seq (.w4 92500525085433286 270014348360224362 316280561820306118 391189935726333650) (.seq (.w4 74804253658779410 212449717735459966 154467620895367967 164839220262404542) (.w4 318142132668270606 264085370 0 0))))))))
def a2 : List (Nat × Nat) := [(1765,11419185926185072962018764695190073191610483703812),(1524,1551065845520921281179997048218647918252270903303688552462),(2199,17746907320127782674589),(2958,196019592829036628038010971769525422399500),(2849,23928355539009186348986571335646937095),(1629,2297198637498533597281557324080746216078540806),(2644,1282539432376095383627661418508),(2890,2297198643480242174471890939114230635324096524),(1539,128456670274200665148612765),(2490,187853813268427207085258224416050351538187),(54,18818651305084328269285103535480795226196813135878),(503,6014043934330934632491),(2769,38387564173817184631922705),(1718,34230927315454418927906119256933670974),(1990,5152326311301360845487824182681745),(2982,11601929382713601264145403081846332407114555817988),(2884,39879416019370908599671928516552171567),(112,326705303171339617993539552770657739956257),(548,39881018483254110594163831214833246273),(777,2676369848565517402154576490667831481969786957),(104,34230927204030747157212619946257031181),(1913,154165132119106110349858030616933464560512550247407628),(763,76473745474503642778460212),(2405,409739848904835930270059243446695134240780),(181,2676369848565132006638876113436472161815765004),(2080,33617214028454346753117763832142477103690001260577),(188,2821370972917903728461095119616234038883631149),(1918,348483375425174680790285978727597753352232),(2247,5006865788588126345808154059476960957504397436),(101,4178674088585164721175370045595677),(2014,335256785887849966888904545461403842463623133841178688)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 283555349611221521 164881232671089165 72693126902131578 212449713489382806) (.w4 350091226260248674 145315951544575522 122382909403205015 248053493581416822)) (.seq (.w4 391182368005627290 129692063092248206 74946223796193482 112803379761842250) (.w4 283519108518317182 212308877199870970 209635217169389358 144336776381143138))) (.seq (.seq (.w4 162771132541767610 269631254489272506 73540378165717881 208933028627023878) (.w4 144336776327665454 14719008867070154 329682550977139254 268459054791957935)) (.seq (.w4 159956790643591474 253688682832040122 75087438037192390 212168234194509342) (.w4 220190202385209238 47507575063287926 295629511794527899 393297244340688938)))) (.seq (.seq (.seq (.w4 48214678000961358 69313215162941446 289710067611535294 164035751307842126) (.w4 271386424028239686 16827336141646846 156012348461744234 99011836068442466)) (.seq (.w4 164031374529073126 266487574666745670 32722343381935258 92123593487221214) (.w4 354122207527762 69878287194062866 306746197120061474 212306991702938190))) (.seq (.seq (.w4 164035755602810774 143345618135357254 65487324041643046 329121250298635750) (.w4 57774747233359626 212577627734678 69737540751523854 20338514898782126)) (.seq (.w4 328279054404489806 133076183911043106 75086669225463426 382176895351856670) (.seq (.w4 37368824948789846 208929399490023402 212449709235574574 203442441198968406) (.w4 266488266051752018 329682550977139254 341360776344481994 20628086027524138)))))) (.seq (.seq (.seq (.seq (.w4 57774747233359626 212577627734678 69737540751523854 73255810520385454) (.w4 203440525765448270 50881401701205674 20658210920927798 357685041819353433)) (.seq (.w4 328274849484448206 156008272906097142 160937915830569866 20629159837374894) (.w4 133076183911043106 75086669225463426 382176895351856670 212027415165605682))) (.seq (.seq (.w4 209774253789747094 143342963898652786 164031095455286310 139167602798827334) (.w4 386256203630455917 32725926393228322 44975104728826334 29909527449243226)) (.seq (.w4 27797429985423246 391179851031447626 66500067482601402 306746197120061474) (.seq (.w4 165159722587198030 273248317092728690 60030747312197714 50881401701208042) (.w4 139159176116113974 251994843053888018 32730487863056378 71715349397982))))) (.seq (.seq (.seq (.w4 69313219518728110 37367635021334426 164031095377039734 259489230400591686) (.w4 237224974619847593 162765716369246282 212449717760107130 69172477719027286)) (.seq (.w4 68470903356458830 157275283606800150 209633494737029154 237256138904113698) (.w4 98873053099536737 259454320975219446 211164220163270 68470916305715214))) (.seq (.seq (.w4 164737716281476886 50881401701205674 259489728659919414 424683654325675697) (.w4 444802281513615466 97322990563824030 164034342437456630 256642912572836599)) (.seq (.w4 444805769148704398 69185590431123362 70413846512834 146167682233478414) (.seq (.w4 236520947875653306 126456586923748206 74944991127342106 92396972230117454) (.w4 139128484236167742 212308877208259318 164737716411111306 157275283684394666))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163332252742911398 69325348723657463 147001008835068002 1171730485024410) (.w4 338685257518755766 42997061716352914 211155629965878 73817613683730106)) (.seq (.w4 203583505226732050 37370787663122998 98727861462834382 99013067651387766) (.w4 400154877913008886 218355134798169146 29204976916824618 32162873467011890))) (.seq (.seq (.w4 1196743577731931 295629429062861026 7952267257912134 27795866579043162) (.w4 23292056470880270 3456458704618138 251999151115673122 42996653513443150)) (.seq (.w4 211155641762358 37374142032193210 164031374671288442 16822487254898502) (.w4 348858016420401526 407547245568929085 348089622163564201 45249144783175774)))) (.seq (.seq (.seq (.w4 440732362030652962 150662374080189010 96346749050618122 142640229869880306) (.w4 113225587931943154 301822631379931638 129975015544399962 348259310937771078)) (.seq (.w4 212308877154000802 273248317089978170 147145410104988214 439456688140259182) (.w4 236931563825826523 22460782738735754 111114078926082342 137012744574537726))) (.seq (.seq (.w4 143203351640216054 3593240801908606 137160620505641178 75088108062444962) (.w4 363463774573365322 212449717750926950 147145410104988214 444804712697761646)) (.seq (.w4 236900126116088538 431008843703583702 111112932247667338 161781924081111038) (.seq (.w4 316876964187803890 308997632160501794 75087644182653806 126315763486623818) (.w4 37092650009431562 209775709844475986 238061917718648946 220328779420340198)))))) (.seq (.seq (.seq (.seq (.w4 157274257258647070 444808951697057554 209633494843067098 111120559250452682) (.w4 9507951771062566 58058696110580354 215963056915814106 244533269579505186)) (.seq (.w4 58196839136166062 633720279205094 22448327346683906 147145410107479858) (.w4 157274257207135774 207522411084714550 381154191964438970 208934140972830082))) (.seq (.seq (.w4 123893514799879994 212451573324254998 267801667208550510 358107842673838145) (.w4 267757785336448062 497239170680014 23574240174211094 147145444535894610)) (.seq (.w4 128708803451883574 157274257258649718 97755760021284626 306038605688803894) (.seq (.w4 440018048797444274 384851697954662970 138982150405957154 122842054245290570) (.w4 393862144010692329 14847918871088546 444805631706337334 97749794551306862))))) (.seq (.seq (.seq (.w4 212308877216386590 164035751187785250 129693463266400070 212451358717839446) (.w4 271412373321191015 249357853563366330 133497730499546881 119419901729775318)) (.seq (.w4 123780903853165842 90994364922531266 59893888258093410 164035944524615646) (.w4 266631039380950878 212456666957548750 146301655106918214 74665014154735818))) (.seq (.seq (.w4 145315900234868490 5559133306433722 393862144010694766 249324593363628386) (.w4 203442252342302610 75085866151907894 266067904868069594 129694000328279102)) (.seq (.w4 310509693445935398 270533469274309382 31600477534228106 143627638659027282) (.seq (.w4 42996593370007610 75096719425208326 249329888965628146 212449619041129042) (.w4 6763 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1915,2297250371551827454851501737195398795159404568),(1899,4178579984588152405312620051406881),(2014,510092051829189693882514178072),(934,822024528430249917664977068049),(2143,12103515066587018235681804430300463815295504264567312181592088),(801,2687520221164397318227779262031253809410981912),(701,4178602278994097617918755135356981),(56,375715600363192667673661492203911150354436),(2478,2297238120888157723409638464834544434825003049),(2895,10425468058162707123339553877106727),(2474,149916210557182828279619729),(694,42374030936450724666487921967104639041),(2734,42373321039727338004448773277871620161),(439,1449202044620612651364966304876321113916787617059517450511661572374557),(2174,5687275377430698633832758043741214328631976099),(1902,633902378470072947801242968160),(921,347130055273398013841678263846323920265247),(1771,12806550466936545743526303794893995337174190388316777681780748),(193,128153553204417190661988401),(1690,259750935145588101928879827726823728426870057385116896840794625248567605004239993530457776140)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 220331266308119945 320249320970457654 154463858222896966 393009459907697259) (.w4 73686926653195478 393890211752384150 43570246342870613 165157665269948290)) (.seq (.w4 144186723270466154 144331300391032470 237956373199132486 395696395878204361) (.w4 34832831297029234 160899356606922762 324333937850649414 102249992524861518))) (.seq (.seq (.w4 120404694532556890 62703045899265990 165168127969797282 34846102721201266) (.w4 221879425909987798 5560971242045450 72097678958302 196692633681989666)) (.seq (.w4 216395203808924214 214701594953848830 163332463232358026 208790448577256042) (.w4 154467732346836802 439460927161438198 12602312737200747 393021975409000730)))) (.seq (.seq (.seq (.w4 214847091437019490 208931001437853654 78573011144611630 150662266841664266) (.w4 303226724909908902 79167227435354902 144191937188796210 165123044706693474)) (.seq (.w4 91270483913945306 42867877693949118 411310345567666334 203582985648021858) (.w4 220049786949145142 163336337309374278 237921566677341938 154467732346838410))) (.seq (.seq (.w4 74246843243270206 47365202529780843 398370756236848899 410924490383372390) (.w4 271421800490020417 410889683786471478 203581490827174242 206713170526671414)) (.seq (.w4 165019363101058825 53410965638156886 266071482697846826 154459696668541286) (.seq (.w4 145323394658012606 433161288190859154 165019672326377921 434809580555928574) (.w4 164882237638512882 266500008756054718 63271291799935386 211121267212458)))))) (.seq (.seq (.seq (.seq (.w4 208938019237724546 45110778233032998 391182127564791330 202737336483123234) (.w4 96765292533487510 3448165349667170 391182127767162802 146303102596223010)) (.seq (.w4 271418433345753102 205415999343400950 159913077580437186 439172429928532974) (.w4 202737336427544894 74241248143115263 35969554635727775 315749591382691894))) (.seq (.seq (.w4 343471285656159762 164874073133748754 215975250340160790 9935305586180454) (.w4 11612760504599786 70375439401118 209359102490127566 144612234047462998)) (.seq (.w4 54717885650638486 93382246375557745 268178636373035662 209212489242190178) (.seq (.w4 202740484691400502 391183832821957631 94226027003842190 212305449766029934) (.w4 219627321141696310 444777320322635594 436218694954977402 78488385035870))))) (.seq (.seq (.seq (.w4 38927249639420074 209071747516408162 25972253750138686 215832288047077358) (.w4 132935222181336730 74247321086135574 416662600803225690 209353394297049102)) (.seq (.w4 215540256026467734 438368304725961034 74664104534547209 38074427932743610) (.w4 144615412587630590 266490890381498162 59607362356446886 152607999907926430))) (.seq (.seq (.w4 161785862914386582 313071004569239954 438331621489324162 203583363441437002) (.w4 146021331221157682 59890039790180046 158682310597612114 303227798920671403)) (.seq (.w4 78041344755040678 371910969953562706 203581714361952934 209353389942184910) (.seq (.w4 163332570623055682 13445470470872470 203448033166557194 439457650001383378) (.w4 273525625840250527 15129733365051746 209353394493527794 59045645005820450))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165020892052790678 165168819284805278 419930323492081618 435943632687541665) (.w4 419894954413338014 203581125840405586 13445272737744550 44550877622894602)) (.seq (.w4 203448033166819346 165168819449431694 93944612313662707 161781121055262794) (.w4 403576737606476698 117876535067741906 203581435062454354 209071914965474254))) (.seq (.seq (.w4 202740484648539966 283986478318162514 391182694369004141 403570775980836974) (.w4 266066487694399062 287599340344647246 67907197632454534 393011164956918750)) (.seq (.w4 250448569093140650 209353394300194830 59045645005820450 59891934006810302) (.w4 165157261657314946 438375503037924066 82265659839946125 142637915105724634)))) (.seq (.seq (.seq (.w4 391187513292687434 145311755284971522 203448355616664590 163332334329207758) (.w4 205126691207976578 158682680051434210 90292570636923082 4300613174374754)) (.seq (.w4 78744963476300130 303643409992190014 145323613996128310 144615412368873178) (.w4 202737336483125042 158682680051434210 263920379335878986 444800911674904502))) (.seq (.seq (.w4 15559612099272126 445368495679803350 13309895710409022 217744305226058) (.w4 396117985772765186 371899459380381886 152634743221726550 143907391215176706)) (.seq (.w4 208931010028050074 209775941779527802 59045645021943922 59891934006810290) (.seq (.w4 25967885673895554 303652479884300702 61011924229107038 408363199275664470) (.w4 202738564793828066 408386834398647958 14855924911378725 202737336549710190)))))) (.seq (.seq (.seq (.seq (.w4 63261516088414210 130118866097772954 19502980620948046 438327983520950574) (.w4 323639428862513654 223001765172153014 123782664790018654 74664834695104642)) (.seq (.w4 386547449882677846 396106191423213602 70375186958310 230600292431759106) (.w4 144615412368873114 209353394300196658 146020128683399282 266492685580703438))) (.seq (.seq (.w4 59607362356446886 218220126654901590 433130895979681854 211770173894030) (.w4 436216014813855746 267757785336447094 96759375153141834 440018607140571222)) (.seq (.w4 72839770013376094 215546122900146238 209071914965474254 205410820435285822) (.seq (.w4 202734179732620942 408354188352754258 352022368262219 393015464271609974) (.w4 444802285982914202 436215847309979671 202738491635473970 248753512820678195))))) (.seq (.seq (.seq (.w4 214279361014606822 47640093180633398 135151474480584346 74665380432776914) (.w4 123923136228427854 90997191011272814 267757785575928162 212308877199215974)) (.seq (.w4 79169332088084602 440018048826017970 73681111071003222 74247144931922466) (.w4 13266925405019086 229344036318019590 202737151657575450 371899094302392722))) (.seq (.seq (.w4 32167652875933338 203577127253902246 312898747510101650 110557339517913270) (.w4 93524186361303542 435379604377510522 11763904709461186 211121264984254)) (.seq (.w4 433964451230712182 209212485004760794 273523740457768758 75086274068025182) (.seq (.w4 202737336533201114 9218406553689038 322335830040318194 105344597902428498) (.w4 117868005197164738 50596478084120582 408260642 0))))))))
def a4 : List (Nat × Nat) := [(2798,20771479608891085701755069245201580063),(284,483222064591219097232806194755118110597131),(648,3371669800420433568021039766234927654550832749357746749456),(1690,2297198645806431726965963657068615521876049932),(282,792315780876008607573944434720),(3008,61147084234341886559124793226399318047),(2919,118239959490912715662226753870550738862656394543489038),(24,13577312601638139461645),(2279,38992027074623897504170049),(388,18818651306446288707290318998861876607263206277134),(255,42373929492212335934697466414412062735),(2717,347130056003651423235013291636293540249644),(2901,510083890472877444343364427841),(1550,2297232674874195571657027671477947089063231536),(1554,2297232674873891325607638271067409854962728971),(3077,280419756284214200969747830965433218097164),(1932,27085312578966218457964391656067424273),(562,2297232674874783801150823715978536837878104112),(2422,18818751666605329352353875900637888083663985549318),(960,239478372992072950016381844483510345830873369736855564),(2746,104913621646056327608644808438755788371164521764075306912789553163),(3114,73960191218939103599088323029026750516123814431413272283887158832354245689355)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 386547780750219257 203588126365656538 163332248490153778 152630237898282626) (.w4 78470698904170698 110552151354313358 266491371398957758 385139916148509218)) (.seq (.w4 440872248983749826 386542051055048690 209071923610062910 220331253406963518) (.w4 14148466366025730 96057560157589746 163333975281829974 273562906302813826))) (.seq (.seq (.w4 55100528755672813 145735114839098794 419503700248170558 160935089673798501) (.w4 28221227571424126 271553655998448498 119978723855499282 48626277593452490)) (.seq (.w4 53422004059450258 62570911266836522 410603424071753158 266072569158512002) (.w4 165019642295561874 351361505622033218 55381956220496578 395401975721690490)))) (.seq (.seq (.seq (.w4 201190783187497202 203299766747338694 212306914496157334 163332257089656638) (.w4 14148466368386690 439461107828068594 145313507797014479 440451243595082666)) (.seq (.w4 59041221095655154 142502911229628478 202745715766658810 633736793391366) (.w4 393021593190215726 440414943604053634 398362501001719350 14150330596262150))) (.seq (.seq (.w4 165019096955399735 42866262860694706 774058344384062 13300115716112390) (.w4 444801263725522990 371899094302400050 13902485254772378 402725358822039133)) (.seq (.w4 251146054546555938 402023226161431786 444807018982080906 398359262531624498) (.seq (.w4 14150330596262150 44367917474197046 402023226422265610 203588126365652610) (.w4 11470971044932771 34692149549269970 13300094229217282 159948810872762414)))))) (.seq (.seq (.seq (.seq (.w4 143907343971717622 74241273676504670 9230462779851146 203588126674583646) (.w4 444805489852223490 71675805539890 440866726023998170 340943104827922418)) (.seq (.w4 144191743872538258 344570961640096146 141797402601655082 50595473167297390) (.w4 396106019646148642 70375187091906 62981956760830994 250449398096529146))) (.seq (.seq (.w4 209494131788550158 207521826962739746 203583363584688222 35543475788812530) (.w4 110556347439683535 105344597829950234 145319752565983314 209353389830384634)) (.seq (.w4 207523613632436034 161783955735652682 100565316238029002 36664394328773058) (.w4 234410224727953402 144615412314736030 14150304632215442 379784911097401586)))) (.seq (.seq (.seq (.w4 375845632618860538 13301975436430254 271130777861950914 392456277032902086) (.w4 11611540939812418 214418500827414530 164882087397626454 334042694275237910)) (.seq (.w4 371898913919283442 340943152073873162 203301514741612946 219625263890634390) (.w4 142502894012274506 32163396479070410 255794420352880242 75085745783770826))) (.seq (.seq (.w4 165163717249273294 72836686206800462 330811586152047894 209207490007082462) (.w4 220331257701930806 309557041641918466 159949274387648754 74806117682843250)) (.seq (.w4 119982782851911106 340975987032133714 79451073178439865 100700497115028582) (.seq (.w4 123923148875171926 220331266281248570 164698147902263282 213297106335898330) (.w4 232013156319563426 326450983131222614 101830095090420034 161781696500926714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 35679240437702038 165017524828439582 156012417258167398 143623609771039286) (.w4 209071910730667922 220471750366926654 220331257701537890 105207670052163590)) (.seq (.w4 212446831683767818 100706054620909754 340140736167088122 73321926955421) (.w4 62427605256450402 146018986170330114 291682814832480550 157281258001074294))) (.seq (.seq (.w4 209353394137007094 214841971666391034 208795379267999742 164039603886820706) (.w4 125927519935862402 311807738805954421 139545190751211186 352021011599434)) (.seq (.w4 444805184941532114 314339815571657234 303084643086834018 142362448624159954) (.w4 144611302002854310 266067900569692458 115798166050251930 6685303707074793)))) (.seq (.seq (.seq (.w4 5985726269423630 322645290138009762 209069891985672582 203158909054818114) (.w4 208795379267868682 303118247082663306 65233808045447477 344600080436233606)) (.seq (.w4 86911792312949170 8205022979492654 231445224249689006 317163386970772046) (.w4 165016271006142342 300405554342078014 66217261369197142 6685732972332830))) (.seq (.seq (.w4 48204112378009046 70375187349518 5559304742043818 135745652132619218) (.w4 203020434948952078 216108974132238294 208795379267999746 141375688416365922)) (.seq (.w4 76082186982458102 329685686217018586 51337072121942562 137863118330209085) (.seq (.w4 75228669449145110 124204628372555862 103381351157796742 344602593117282050) (.w4 322783970271890206 154463991499262162 303079746702606790 209071910733549570)))))) (.seq (.seq (.seq (.seq (.w4 212449713533032258 100701480487686094 135745411481406738 159952517167388494) (.w4 117026754248913250 209633473521851786 10074830523052234 5559132982422482)) (.seq (.w4 203013953667538754 258854959273809882 36524644590620670 26680261960602194) (.w4 318559530529652970 152639789856662674 142215543377170934 142078856177851990))) (.seq (.seq (.w4 300551505801713294 21040484596915594 214983065635460566 23010783551498538) (.w4 43277050404995078 161750460164014094 165016008921777206 144186371037004814)) (.seq (.w4 222160900812902694 35818534779127923 162772627092080514 7388969674016882) (.seq (.w4 142358716407686290 203158900354260566 329685686309427210 196681282106360022) (.w4 211808465917910 493901920010402 396528004585423018 300551681900616894))))) (.seq (.seq (.seq (.w4 214841971659315166 268851688991303978 164734379416027902 273668317582791250) (.w4 164034256488959022 266070782578202242 208795379086075034 8374810457321159)) (.seq (.w4 142779185030834494 20065071468325146 8938151229194894 5840620799328266) (.w4 240591864071913634 158694375256818422 141664662404661370 203020434892066782))) (.seq (.seq (.w4 7538627731200002 214701594936803926 222160497298184158 109709160952664007) (.w4 26955547757449802 232718029229195986 152632552994055122 394702720875302854)) (.seq (.w4 141658765480363354 370779508196053286 209920025090660142 439457791887872566) (.seq (.w4 295205233618227143 158686545482026906 25403939266169354 322647794045227538) (.w4 209914299651522718 142120994110905738 0 0))))))))
def a5 : List (Nat × Nat) := [(2830,2150187981331985842827879398981638),(1779,34230927310498426239033782655177326623),(100,29232731434908665690275310995705258126744211554336),(2422,347130056145601061220356626937711302287421),(23,654744650355928496283641573460743815634996),(2416,49513720482387452855017909713907098832222661582900),(894,737766402411915004035178372085149407387709),(940,5665075370766530698970503528244155595093352605),(831,6043830020219915215680570474652387940690722861),(822,341693515399319514821941100555),(1009,54736204979515190405167137744737149891600162290590397273542278454685791821832)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202738947205173189 212168135431755786 439457521248049046 143201199997095879) (.w4 22588944612492015 164736191555637586 315189918291267642 209353398530673710)) (.seq (.w4 97075600317288414 202172363406381469 26395380799573942 117870457623480998) (.w4 212314439316867146 371903780240562070 144336776220318758 164035755353505898))) (.seq (.seq (.w4 11161184818763590 161782400790234538 105210092528936882 95774143681857670) (.w4 268187050214363730 4298667598616174 47510788646309814 208929768913050662)) (.seq (.w4 45669669440524254 3729713311590730 209633494879244218 72978900046813278) (.w4 287606976834900470 385562051141505266 45670622799665046 371904978592926406)))) (.seq (.seq (.seq (.w4 141652395851455002 219486510596691610 22424212566510510 152630933776438982) (.w4 242883886143049694 145737369643457441 147283071359627466 129416433673637886)) (.seq (.w4 266075987868322466 146016976125893538 212454828662526538 209633494693122014) (.w4 268179602784983134 383475779235024902 72984652245045833 272540437812939434))) (.seq (.seq (.w4 312088749983599542 35400514321194986 209358715700970526 219486510596691778) (.w4 62843693289377718 18936005449986250 23575460117152386 774071619223610)) (.seq (.w4 224137616480076374 217377505799122758 201197719561377498 59883915244930370) (.seq (.w4 416102613559380030 309696263202377658 413984362270367898 292244686967738870) (.w4 396110318887700986 145458428407121322 86767094774830922 391182127490076278)))))) (.seq (.seq (.seq (.seq (.w4 117869933665785746 164031370384580694 56372062239397702 347103841560626806) (.w4 438467651614606890 71715521899446 420036001362283566 273246238339574090)) (.seq (.w4 3737663121200794 164031370272506606 76635924217927774 212449717994850378) (.w4 253580167129929522 6967422981964605 23433502628839438 35818534763168378))) (.seq (.seq (.w4 160938079056233342 291968838356246394 150664139328008406 253549273312854478) (.w4 3730348803564722 203585115719405534 92115196732183094 212314439115148806)) (.seq (.w4 291259829256260530 219485140597151638 291123531645169866 109707820913730130) (.w4 112522489035167558 391182127481424002 291259833551361938 411418601701316502)))) (.seq (.seq (.seq (.w4 62839290721017074 109994346679838398 300980474085315158 292246331870876062) (.w4 291963134526034258 82263873069592790 291258510741277822 273248317092735854)) (.seq (.w4 164734675565876890 142641767527944758 154463798285111482 16260147134923178) (.w4 219484912730706162 390066298345074890 419327361778255702 57210787921331974))) (.seq (.seq (.w4 262128333186606358 209633494733757446 32761140903221342 78323120508176841) (.w4 112945268301432906 208790439967654818 154461934078463930 290799835172245918)) (.seq (.w4 213714787432204578 437636150190605434 273248316925481558 164034569981466262) (.seq (.w4 154463991365310278 162771557594759594 152634210936488398 32763348563984830) (.w4 144048176243216981 203444378244416418 209633494843065666 16260147048681766))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71285540410988638 404697286000979202 164878281956198186 143633526857859850) (.w4 160938255144521602 252421372041306202 112946136224571506 75085973412055990)) (.seq (.w4 203441079849650194 164737677753782838 144336982474821590 152632346729843698) (.w4 14993256338620862 219480609310444218 50889399257696559 147286817466287774))) (.seq (.seq (.w4 284650454483800654 164030988169714970 154462741497190214 147147742228581050) (.w4 287605095572347911 209353394190093834 291164090265704342 112669836299279365)) (.seq (.w4 121957917869410878 142642471797328174 154463798285111482 16260147134923178) (.w4 219484912730706162 280855093821542434 287599340301912542 219486596537718578)))) (.seq (.seq (.seq (.w4 438721640082508094 252417725577113442 403851258684966654 59045636335414478) (.w4 158682314867545806 273246238266165550 164034569981466262 142642244206008134)) (.seq (.w4 14993256251068658 82725156797485586 371899124383820841 39336134818213078) (.w4 17944989841172162 156016424532772494 291963134639673822 74951897361101014))) (.seq (.seq (.w4 117872489149827642 391188737554581578 154464360863697198 14989038718882034) (.w4 208929154739012030 273246238328690578 164734675565876890 157278466316898870)) (.seq (.w4 160900658338535518 39341168292996550 60736183005289054 203588131018049166) (.seq (.w4 209633494733756054 394852390909745246 310968399174504690 145742008187818486) (.w4 212314439115148982 291259829256260530 24572042777532310 5559132990014810)))))) (.seq (.seq (.seq (.seq (.w4 389491190150137618 47358961737605482 439459505586246198 432594120830263411) (.w4 300967915836477970 219486510596691610 126319933917012083 152634606015023726)) (.seq (.w4 143908396281825354 391189381686039030 381329507121563098 145312992219571926) (.w4 43278682745286594 49611732420866030 48203987825919762 774071411607182))) (.seq (.seq (.w4 5994333383753734 165155612241494194 74239521539173182 209353394300194818) (.w4 164734688515790742 163332252742915734 270967841067705498 74663979980495538)) (.seq (.w4 212308877427285030 253576718334498710 74804717502406553 51020627682595058) (.seq (.w4 347134051031389898 393295405960726546 109712609691905862 164741568996775730) (.w4 329682550977139254 56229593874107066 381195670461984970 146157735008078498))))) (.seq (.seq (.seq (.w4 392595094348826702 204284538312790518 165166792268779518 217523092237652562) (.w4 73537556219107314 425813273437603470 208929236392946902 273248222600566674)) (.seq (.w4 203442252283189346 329682550977139254 67766876656959862 244644566065677886) (.w4 96625904622832282 308889991526553490 40467064040919637 158694070570001862))) (.seq (.seq (.w4 78183577045770826 74945004003593138 74664834717519542 154467019548729430) (.w4 212449610454079282 209633494879113802 5699875027882530 5559132990014138)) (.seq (.w4 439452998516279058 397795544141570635 204284538144097906 436783835601245898) (.seq (.w4 60730444776810122 403859217625450126 292254745611014738 56234052168782238) (.w4 775527266453382 5700059404500998 157276666893107358 8779))))))))
def a6 : List (Nat × Nat) := [(1009,4178671603634563303494308405125137),(689,85739282896073918274394752178540773393),(2739,49514121830461660428189119229895449681297863221263),(1725,224512595445287957236298877584716105694293151556141067),(1768,5132048865549375249726230607814815),(2724,3163234689964717289269735415711944081756055954889566724111),(2855,3163234689964717289282861805854024373865550363673093087247),(2984,20462283046779874676557563480508492185917878050827),(1592,505113691761854417645147922439),(187,344405636707662826331204347931868189270033),(2068,737774545495236246580246137393843052716076),(1793,2843689414959672067110684473031572585691873310),(587,594271973393493627144683921425),(2417,377171192995266441643672240931734385507884339600678926),(3073,279803768170712944603172053006),(2076,36225540053085803300148659623278411793),(3024,4868288385439892647383545554280462),(1801,326707297784228291968414079640088691081260),(1775,48966081443248605375631187161537448816505600081934),(2194,444694548962294870413170096263025144425295718695912803691229952826349415714373636)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141658761182388809 203581804209708630 163332252742915734 425708708182959258) (.w4 382740257558043653 25556475244260754 26955590691262498 47645852611710930)) (.seq (.w4 343481782641431058 163332252742910058 319661701817773598 112522660771597306) (.w4 292243673182831038 165018933848386414 162773387253066610 142923242507278226))) (.seq (.seq (.w4 164029656628003582 164745906868000582 161790518520490623 266917445041853010) (.w4 26955590808574866 209633494693119306 391182127479065986 78188245471532946)) (.seq (.w4 212452127216961618 141658658295452194 418672254714843106 408772062875950693) (.w4 90154247755731130 310550043569097214 74664048721332998 141658765480504174)))) (.seq (.seq (.seq (.w4 144187010799701982 26962909586464138 415391681385534006 145453763044545098) (.w4 23012162408227758 5713055975671854 79590366752769702 289005512602356126)) (.seq (.w4 109009961786614626 123921641352923270 152638613029326166 321387367043367354) (.w4 145319576747714890 382738629816037382 273246156724311858 209775928715186142))) (.seq (.seq (.w4 203585961697019210 415391681385534006 407904107272409674 61014067104121942) (.w4 72703173072694603 162773589333967574 413568459002293578 26955590813814714)) (.seq (.w4 300968946359928138 163332252742915738 391015496744775198 72692448594701438) (.seq (.w4 3730997312950202 71285454854391462 72832842135580798 61021270069683746) (.w4 59885255331087102 209633494879248746 379116636903248418 389503551131680925)))))) (.seq (.seq (.seq (.seq (.w4 203440405265712210 374302901745388295 164878045781492854 334045366079921086) (.w4 412712686749679638 5559304742055930 165026591764975458 343481782501714654)) (.seq (.w4 154462423720994526 300978687496104574 203578230755886758 163332252785513014) (.w4 212449614684565022 379125020445967102 22590044254438669 283520104861212802))) (.seq (.seq (.w4 15696943820374766 371905786184532394 45671232912175214 142923242314597002) (.w4 162774473925133054 163327682789316250 320260097062807262 164733344125358094)) (.seq (.w4 165159164425044447 119284167762324982 45249380988423362 396119274221273686) (.w4 120264618430901738 154464051386584058 208929154426798526 158685879791851410)))) (.seq (.seq (.seq (.w4 59888214563695126 391325622409957922 10344276414496874 159913429685700162) (.w4 22593398451145710 425813569677501718 63685249225665530 211129876294582)) (.seq (.w4 224124624157878602 16818132019915582 162763727902285398 163327682789316250) (.w4 320260097062807262 164733344125358094 164877246964728287 425801960672395750))) (.seq (.seq (.w4 211129876294846 142927258109149362 370500820715471275 775613128184050) (.w4 164884162109714614 22588888868522990 203440401211392638 165020918113173930)) (.seq (.w4 59889988347702130 17135611737866346 307450696495337657 89869126363189846) (.seq (.w4 147291975736429562 775613508161778 14989064370334718 144608591904448086) (.w4 202737336341169482 164733344300995154 158684866237245770 244681603586304534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88737904957141218 120262724688218186 142637923479129082 142923242507147058) (.w4 15732128403362206 14988544850603001 26392713634974406 371898939868778790)) (.seq (.w4 165015218477012934 320253139388148594 203581190173687914 379081267614122750) (.w4 244681741337334290 139262036182109750 212311003326646758 90427184390281018))) (.seq (.seq (.w4 146157794355682698 95912613640079110 394700573217719654 219906760215571522) (.w4 4156469997541654 212168152654352310 379081267614122750 329684170185839122)) (.seq (.w4 164035940184041770 391369181973915358 109856289195233781 147286121637813758) (.w4 62429177309761530 404843782696796798 196681342263045074 778516554384962)))) (.seq (.seq (.seq (.w4 6275224244912134 391320738848506018 329688881843608970 214842336738220038) (.w4 163332463232620502 162773589166856006 209494140375209778 164734052739256250)) (.seq (.w4 402977298691330462 59186159020082158 239472483631181090 164734052739256250) (.w4 216108969837143774 300551278312101894 147289320528254942 282398272400199638))) (.seq (.seq (.w4 114492667767101546 95915529699133526 165163686878186114 209353398533555894) (.w4 208795379214260110 209633473521851786 165159666940153015 444242917945580366)) (.seq (.w4 240029059998486562 58207886106373074 70375319471450 406522152875917446) (.seq (.w4 212304307324389110 273246156724311950 379081267614122750 214701646488741598) (.w4 300551510096287706 141521605749970910 4156469821380214 209633473560124054)))))) (.seq (.seq (.seq (.seq (.w4 273630669251614510 67488665913986910 160938255034557998 152634842211755026) (.w4 376269747541446614 358619238695046 245947245614008058 393013870786053706)) (.seq (.w4 154461199874987478 239469155030079086 329688881843608970 214701594953848830) (.w4 209914948393178762 212449713530017606 158686545404956602 59228709586938390))) (.seq (.seq (.w4 142790270188333349 226671191885549602 74804253751321226 123923136010062614) (.w4 208934231178807382 203440882126362414 220049765493442214 202737336490465098)) (.seq (.w4 376310270638755886 315756862418650877 150670852576319470 142640191163666674) (.seq (.w4 203436862036971450 164031370190193994 350482902529934994 141513827606135790) (.w4 372606256720055746 26955552099208578 3740227306859030 220049765493442214))))) (.seq (.seq (.seq (.w4 202737336490465098 376301306983813686 6272453991663377 4152209388285974) (.w4 63661747988664250 56365426762121238 4996183310277478 142782500738904174)) (.seq (.w4 403994427535592066 96056383201026642 308994195898173462 209353398595168710) (.w4 379081267593809850 47645848373104642 145739809036505634 59897019200907614))) (.seq (.seq (.w4 350086308470390890 161753930645439230 393723043093355674 165014776332495850) (.w4 62992483591716870 164037881551718138 22589447072426987 23158289731486330)) (.seq (.w4 56371645476306946 428200622520075850 152638123693908750 141665594285425082) (.seq (.w4 203588345548181470 154465533314535970 350084616156295190 26952683242721326) (.w4 59185119827268170 23197971067349995 0 0))))))))
def a7 : List (Nat × Nat) := [(3024,4868288385439892647374199437008910),(2898,2576145821316570926877334963568654),(2847,4137926030070652735409089690312721),(705,13293862176462772672325692352972857358),(2693,72543149969565742186995729),(2487,72543149969565743327846417),(1701,594273484550682574289520173070),(420,72543150158763657861111825),(3077,21924821758601873195893894541480565301914730856459),(2647,348489025130966783610484681970688624566283),(2810,326708460960062361178353472728089850134539),(164,737772384972427686518556280704678035570746)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143905162097263249 388790200340384418 212449627631063098 244074697185366430) (.w4 161782400833887810 379785148208972826 23153226314362194 147293852701234802)) (.seq (.w4 142925312678635870 219622304614394390 154465580522477386 164029656550551574) (.w4 164734052932191890 35396112222300511 110413599909546006 16267997529607254))) (.seq (.seq (.w4 420072405294062986 433130991707820325 47651208450474750 164042361063800938) (.w4 273246861227132562 395551011190778207 3730997312950270 51863333564155558)) (.seq (.w4 423132294701842438 389503972114235554 4152209346337038 47645848208609210) (.w4 420035481490882666 51414880882463286 120682402899494338 152629980461601362)))) (.seq (.seq (.seq (.w4 225684449117810482 47645848208609210 420035481490882666 51405075472126518) (.w4 23439073201423822 35404208226507126 147003989824311798 59883915136929758)) (.seq (.w4 21046587574130262 202737336427552322 155979321447231138 62987832350016030) (.w4 431993864388284402 37086576993185550 90008236118970962 141658662398398706))) (.seq (.seq (.w4 47645848208609246 220331266142306410 273254652160578082 356383087949190922) (.w4 202745535585911014 223321349359338826 146160238954743541 99860139351290110)) (.seq (.w4 165168870870157994 11476919577675798 638354551144794 1618655115937534) (.seq (.w4 412431216089564590 142357097295715074 23155635612221982 141658765477746490) (.w4 203440439636725726 220326365532325194 273254652160578082 154470962112179178)))))) (.seq (.seq (.seq (.seq (.w4 21045260335654462 350086308664645386 246783337250263626 94659427920711642) (.w4 381614160092007050 268038259785795670 145457234360862462 423843532977012742)) (.seq (.w4 165015836889132858 350225714508274038 344459716497838038 207518068719692778) (.w4 209212416487139678 273246156724311870 379081267485806558 47645848509550594))) (.seq (.seq (.w4 163330882551349354 439454613576029826 62560036373311139 161790157565535214) (.w4 63687310782302290 211130126107278 6267854223118370 420325129918546082)) (.seq (.w4 215686787634245002 163338673844852678 202733805825754790 350086308470396570) (.w4 142919742264119710 439457834780661654 41447583453981207 214277320777997906)))) (.seq (.seq (.seq (.w4 220051346088990662 163332252742916210 12919036485903906 248336012062432945) (.w4 60451791521652154 108442012213511922 50466327590668362 145456628961318630)) (.seq (.w4 48214879869938602 70375187349878 5559304742045326 212449717842417134) (.w4 200907564507664314 266065675783182322 425671015789826290 164034570136791574))) (.seq (.seq (.w4 208795379218585414 71284844782919202 38352483887416714 161782125911419886) (.w4 142223235730969026 165159885810370770 86204346720391462 350225693122566570)) (.seq (.w4 215827520684756950 144191765400328314 200909007553367986 152633489202285578) (.seq (.w4 164034570257247914 379089415261460294 82263710043805638 145323394658012606) (.w4 208795379218585490 441146254129076118 431576539805200286 49610237465530706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 497423791097618 5994530952380438 400476114475090098 74665015248623286) (.w4 212449717765876590 220049645227417174 200909033263662410 343482667393158502)) (.seq (.w4 163332252742914634 425668653360818474 204605406740425238 154464433743011257) (.w4 248755419794835126 48624817264723718 273248076743126222 152637925801400306))) (.seq (.seq (.w4 379089415333555882 205414647252457414 163332252742915662 161748802495523114) (.w4 68758580298984094 60453105796584022 69602279404667302 492591952234246)) (.seq (.w4 393303227072972130 212449631926168466 219627432762351190 152637925801400138) (.w4 379089415333555882 205273909764102086 209633494876755662 165021077025919522)))) (.seq (.seq (.seq (.w4 307558819240941238 82125167184775546 80161993678466330 497492556841074) (.w4 62562411480285186 14849916062867558 425532090519070434 161782624326457930)) (.seq (.w4 143907339676625858 74950750663412314 117870513464872454 145323394859731018) (.w4 212308744072670326 273248317089978166 220471862041842038 266065675771648114))) (.seq (.seq (.w4 343482667393159170 164739765265706818 205412628596071970 163332252742915662) (.w4 200951360229157162 161782177669389633 38633607047877086 79169551060632730)) (.seq (.w4 165019745341742522 200907259379124246 425671015789826290 379081224664456790) (.seq (.w4 164037825723570118 208795379218585414 141374090845263439 74814209417349746) (.w4 82686090147343714 27378408934679162 164035673877316366 370781196068656966)))))) (.seq (.seq (.seq (.seq (.w4 157279170628228910 307725418652740118 244675037886357486 78183577000938078) (.w4 74664108875909798 92396972231034962 208931199106484798 209071910730667922)) (.seq (.w4 158686317944444734 248620238979444938 74805868690476162 91130390688368714) (.w4 329682572504537570 107596195854096002 157280532195645330 222825015514436114))) (.seq (.seq (.w4 95500550126766646 92256861854964522 74805868690475106 233134516438894666) (.w4 209071910730667922 285074079011673918 244678551061335926 259597008420809126)) (.seq (.w4 114212365313314618 212449713530017682 302658758549741403 333062067359261550) (.seq (.w4 123782441599447422 74664104533363258 255089985540267866 202742413089512842) (.w4 209071910730666530 158686485396789054 93522923853093971 76776159149890890))))) (.seq (.seq (.seq (.w4 310540083476761202 156009891933787974 143201234091967242 141658670988203826) (.w4 78226427794362954 73537156992016597 152634842121176490 107597097743878446)) (.seq (.w4 157279170647892878 164029639449324054 107774123499263814 383299956196573525) (.w4 436222019360991034 15562872026771194 164029639359271154 21473128485849134))) (.seq (.seq (.w4 336023211043129198 270992312550101050 353324722319987190 157278466177173550) (.w4 164734684039162390 158687649339211866 21462469490552987 410472771328344222)) (.seq (.w4 244675037729591222 127590471297470498 15551782443092638 93806194031538626) (.seq (.w4 437768993479396318 209353398595162526 379081224642959254 3171620791584942) (.w4 407736886 0 0 0))))))))
def a8 : List (Nat × Nat) := [(2693,8855364986519255621649),(1427,8855364986519255392266),(2006,49145802775855086443268724389844450311672024924206),(1812,326705303921910113215859600659857986142252),(555,8855364986519255654417),(765,594273485953135072930322448401),(2510,280426568963164849719160219787312993804299),(3110,2676369850393408755118402358123292725400969227)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107740678597062809 15564019060879515 108441496947593718 349556867743420346) (.w4 75280062160337 279859036107646262 117598109616512814 74670714490391002)) (.seq (.w4 159954767653438042 108018769094974998 73686857768831102 266068935787876946) (.w4 143059788306123526 208790543127883930 379081224642959254 144332696029959758))) (.seq (.seq (.w4 164739627626464586 34669967486290934 27656228606246918 119139195324670054) (.w4 145315122559001910 391188419739197202 88738493358345534 208790543127873702)) (.seq (.w4 144191958664026006 268646092077470198 1760517832377545 142785988269379570) (.w4 268599775099030274 266064262670784526 425668078047007014 432276357291781586)))) (.seq (.seq (.seq (.w4 209212652452380794 220471415296300854 3168047468845174 437768357857268278) (.w4 159951413399193646 209631777031785470 157279170683406510 145459772013914646)) (.seq (.w4 223723065643606 42855877508399106 144193895733079894 73682472660567710) (.w4 150637309619409490 154470081609408446 211280214306926 85641049100978658))) (.seq (.seq (.w4 288589798584815654 37929923640234582 209777565469708286 59602422999617542) (.w4 159951413399196214 209631777031785470 96480309392250446 157279179488825758)) (.seq (.w4 379089415261466778 21473012577044654 410465598736498970 47643962825705982) (.seq (.w4 271947273838329946 431154326058271806 160935802844682670 86633298115109414) (.w4 279859036178687502 404697225509409062 266634913503055190 134478735393368942)))))) (.seq (.seq (.seq (.seq (.w4 115056489581842042 75227642896648614 124345374270752846 266071482762333634) (.w4 212449709238333250 144333018284758858 92961511386710106 142358218039559838)) (.seq (.w4 108020903642468854 78186072235517754 96480309392250446 157279179488825758) (.w4 93005706873874966 119136974793286169 266635712343509310 119419862794054510))) (.seq (.seq (.w4 113225587969166610 123923161805686862 209775623945262994 88988539137886718) (.w4 260296598282897490 165164249646697858 144045976861086174 209771973246791510)) (.seq (.w4 438726948396667382 205841588570883494 164033947354470382 426404441262331718) (.w4 404690654272756297 141511671639907242 158684462466009682 108020959526596606)))) (.seq (.seq (.seq (.w4 59604575062920154 78191243422274130 164029639468320074 437767245513824070) (.w4 121670309691830271 165160040481627530 245807405808420926 5982655599675726)) (.seq (.w4 213694033232854 11753867347820558 11192227370172758 208929236064346198) (.w4 209633494734018454 152630280865910786 381441280458428710 63261864234522310))) (.seq (.seq (.w4 48626281843458058 47643963080649642 202176902120177754 492764151615414) (.w4 11893861817188694 15555884070280790 152633068299682062 96480309268777994)) (.seq (.w4 209633495015166366 437768984975575214 432278496314723318 312339173619732854) (.seq (.w4 202322227739166350 12046367505580046 47639981652246858 92998577021190234) (.w4 37932466454335965 42718868000280666 43006003889898666 212161015906474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12033413884215310 3168047539355978 15555892852494902 42830083064664358) (.w4 27655348479657962 368670017776976950 220049546425601410 161784140371007126)) (.seq (.w4 426404119318956546 432709045162542277 307867852734826518 339813550031056726) (.w4 123780899852979922 165167049837583946 145453751388676106 245804601346689618))) (.seq (.seq (.w4 203442522868486438 9500255191892058 108442892769366518 158684462466007954) (.w4 78186072287946446 107747906985203278 157287335329862082 250420537135016470)) (.seq (.w4 106895059878478910 164736518319967242 164031928885514614 38217870009407302) (.w4 150670732098973695 307867574370898398 401172569476104978 70375188802554)))) (.seq (.seq (.seq (.w4 391180280567760070 121675884592564298 212449717825113950 165014801922857070) (.w4 432279909343897402 266068660776146926 15551782460130730 209633494831793138)) (.seq (.w4 230035431199255691 432733676867629066 434669663567152881 211121576029178) (.w4 42996623548547074 133489939765593282 74804253667437422 401175992390848962))) (.seq (.seq (.w4 432702448221494858 145458454177586570 212309079118121554 203447608058517398) (.w4 353326500379690314 152635937196016626 209633495092236582 312343915064002734)) (.seq (.w4 499386627854390 74661604879698050 45107909422940478 209072018104586274) (.seq (.w4 3172991039641406 431291040589841667 156021015815070998 382606800045412050) (.w4 123923135990270026 158693125383069258 38077610385674838 51021735463158850)))))) (.seq (.seq (.seq (.seq (.w4 45106728029203594 35536506122604838 141658765480498994 144337862949281366) (.w4 15554780413493338 209639271574343922 439457834835839150 83535999507005779)) (.seq (.w4 105067057062547454 164036026126374718 42831624860800838 212443670694135786) (.w4 217516185759717014 14184342163757098 154463093662096933 165155874363343962))) (.seq (.seq (.w4 401174489152298522 209775928885317338 401213676519363062 275356647703650709) (.w4 84801829428989686 74949518023003550 117870513459629502 401184148689717322)) (.seq (.w4 208929240359705994 209494140375472018 164036262359406486 161782400770971462) (.seq (.w4 202041976085131466 47651882699140858 152630280868003930 215545861099033170) (.w4 396117641841388683 45669317172987782 244673513064697558 223001438800515130))))) (.seq (.seq (.seq (.w4 93944612176072238 213721345847265358 202174244741909570 141511675541657206) (.w4 212308877457043566 212449627630933818 219623236785869174 3171620791588682)) (.seq (.w4 107740678597055030 205835154612752978 244675011163173066 123781543852711498) (.w4 213721345847265358 4156598625963074 209212755530154106 219626981842163518))) (.seq (.seq (.w4 107740944842561354 269728306908475594 165164047869484354 41166984660323394) (.w4 62565061479041046 63695668716438110 154460241754795002 6275834130268182)) (.seq (.w4 272831507716833438 205126446213569930 401173329761474222 157280789890668586) (.seq (.w4 164029639359277590 165019363003141110 200905150676805434 401207758004359754) (.w4 403295159204380833 78185806038244938 272861203055445322 0))))))))
def a9 : List (Nat × Nat) := [(9,27085312578966218457964390006799982609),(1690,43939203172443645763975084409918911234727469596702),(660,18635885487917415330678029840545192640554865926155),(765,72543150140763558707314705),(3071,34230927310498426239033782654976000031),(3074,172882219810330588603758756889296480903179),(320,150423231074472868925835915841733631374796406212665355),(84,4868288396927123255228171276476433),(2850,4868288396927123255233119951265809),(1938,23112671010144797058334339099901616839045022982161)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45079507767726665 396112337511711890 217439537409242 5559305130278914) (.w4 164029639359272598 45146207296493382 44263862379681785 223003006703173638)) (.seq (.w4 213712154635208834 4156598625963074 272820998120079482 165015068172037258) (.w4 208929459684573626 157280626685187894 144328680350099990 164029639468320074))) (.seq (.seq (.w4 353359936872716102 272543186707225993 209633494992363498 218225945069859018) (.w4 56518117124015758 72832820834533382 203442179327857238 401212400716285258)) (.seq (.w4 27942703261746117 40885178847527898 381328231192664122 276913358841131190) (.w4 156009771848506282 225821630245051786 111114529920847298 11897255204560878)))) (.seq (.seq (.seq (.w4 202175567595770150 212447557265981558 3168047468844630 441753202805903926) (.w4 154467002348678541 143060913344945594 408356499126814742 207518090519063770)) (.seq (.w4 5712781097631750 441717597694525598 379081224765511474 164734684155807918) (.w4 200909162133782618 441744277997685750 250306465916981749 154459520574884614))) (.seq (.seq (.w4 138417607116917682 50322540769643798 2464381733769250 78188013658249010) (.w4 3171620791586822 205131123751982670 2511501648925238 44263862379681785)) (.seq (.w4 44123374105429227 406240669309140994 165161741346605078 48345051681729450) (.seq (.w4 273248093597925382 144328680349832790 209633494734018198 69455300199158346) (.w4 267724187054582710 11897255204556638 266068935654583638 2476385878081958)))))) (.seq (.seq (.seq (.seq (.w4 144328680515771990 164029639468320074 353324752500627270 206393066795728967) (.w4 2467941950883886 47644044370058838 209633494692598346 71284479525885518)) (.seq (.w4 27663822339114178 160938199199974266 35679494038560718 86914893167930222) (.w4 121669841563748426 154463175304744382 350225693122564282 78186158232244182))) (.seq (.seq (.w4 107738952020334690 217802045877850114 164735478537590826 68903999600374027) (.w4 69172619763189486 5560438666102554 35679201845379114 389491572770645907)) (.seq (.w4 173744748109566778 174029165083431750 60733545690108750 21467795206509414) (.w4 175017943774604282 176701291945333622 179938335783981998 181909700006188046)))) (.seq (.seq (.seq (.w4 184442094329861186 187679142464394386 191338428833928426 194856973420402018) (.w4 197388809399768506 197668343052832058 119424643373667434 74669374633349950)) (.seq (.w4 115338239486265422 75088713635401150 268039801696490830 179515380207652226) (.w4 212306888526331942 198798091260467002 212455236870542878 171781673178567814))) (.seq (.seq (.w4 169804974622708486 167975331437679310 166427167524590234 166006239286465138) (.w4 144328680349964186 3174932362368198 212027234763478606 107741262561744030)) (.seq (.w4 195138809196914490 217374816955996142 205131123627982918 266077701644027950) (.seq (.w4 165021102603175334 381158259293622310 158685914403508282 4154786259217214) (.w4 74806688860146338 195137465027340938 209353398592024842 379081224708888386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203440443979404878 2469484117689674 266069249063587878 209633494843327910) (.w4 110422197391438026 215820283220470 60451593876877334 165168011863600410)) (.seq (.w4 73677628032488874 78191243422274130 3171620791588502 217656807460247118) (.w4 209633494880682054 63273898497054123 52143241583593026 203447934377461182))) (.seq (.seq (.w4 433161064835908938 55944721446936257 63542982435472834 277081369239947006) (.w4 287599945889286817 4156598625963094 209353398529228922 389468393946027926)) (.seq (.w4 497294941421990 51443776142777786 146168459865169290 433124660815660786) (.w4 78185806200249942 353325809028891978 205129328128890586 195137013893239350)))) (.seq (.seq (.seq (.w4 5981470319353539 52151410611392806 79166407164232858 277046240579880982) (.w4 273246272672305234 164030996597380686 142359257422305094 2469187636635450)) (.seq (.w4 4152209431762347 266068446085422787 35255722272655563 75250014427486) (.w4 38353506427543502 74666174718356334 123923136208898126 203440362500069266))) (.seq (.seq (.w4 144191954326586698 72839769971953614 390020030620045910 65661011250447274) (.w4 263676620788174778 227750033024287810 72833104218107222 41460278514782794)) (.seq (.w4 350226985816756814 62423250507340126 201190375096648974 120685684196579438) (.seq (.w4 405394337413530898 157282263126574538 217514828465121814 277046459627804310) (.w4 215539560234692346 78186072287937866 217661308410336846 390058979630219334)))))) (.seq (.seq (.seq (.seq (.w4 350229837573336990 220049202886553710 74051778973702 266072538988489986) (.w4 165157665583599990 154461809578547238 3172548854226626 209633494734018542)) (.seq (.w4 353326491962378414 281943062649968682 160942232168367038 350229558449998926) (.w4 215867232691870 59042226451974838 325038166594490422 42856483262107618))) (.seq (.seq (.w4 72833241886818306 128003161732094762 268036838025661098 266067904924027390) (.w4 209353394297313170 203447608058519126 217516435044109302 277046459756779226)) (.seq (.w4 215539560234692346 209633494734012486 52183451254065326 446890100603695285) (.seq (.w4 347985073028140098 205839359588110710 423135713527273514 62982274702182574) (.w4 165016524381945862 2469484197250506 195132624428797958 164034569981728334))))) (.seq (.seq (.seq (.w4 270261782649182022 164887447492431190 202323451974714970 201047825042703630) (.w4 213028288538426 59604574988348342 165159155632771666 144339684116735650)) (.seq (.w4 423135713527273046 2469483791586730 78186072287937866 404387469398971982) (.w4 69033836183094086 96477508985098578 111113653746728974 45253457058137358))) (.seq (.seq (.w4 72089247492878 165159155939619082 271695626224084642 73688090325223166) (.w4 266065813174814366 423135713527279798 2469483980330410 212449627631068986)) (.seq (.w4 201195808244833878 47645848317921454 209633494692598346 86456342384285262) (.seq (.w4 120267908508232210 263394553900108094 448181007799229106 76776159030746646) (.w4 74945003988650406 95915529699002442 235768478 0))))))))
def a10 : List (Nat × Nat) := [(314,86404687784131501188475054907468414982),(1466,179607956601236440588432388889332826724176231995113483),(3077,179601014624586116750133704097908233572882273691467793),(2928,347130055922447508416942601362558121271307),(1968,673473536366742330536718639115),(562,77078355958247052891365472),(3117,153824579472831979865659818377482892050438),(1941,72543150140749259351793681),(1798,1009804498194681527504328957222561694787715663515881929595958081868462641170661406)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 253545476782885537 158686231937223726 425664852124303478 107742886166602638) (.w4 209635191397093382 157278466316113714 439455193430960662 123927366668162887)) (.seq (.w4 94085289515355310 208791977582725742 140006736262010766 74666080238116049) (.w4 165162909473123614 262411457406902938 123923256384496426 209071910733548722))) (.seq (.seq (.w4 164737553202091838 120543984586000558 164033814176800138 209633473521849986) (.w4 137820676559671670 124350055998621786 139271910337220642 421865661625337534)) (.seq (.w4 210058456081575198 233141160930642618 94085663217487598 139968468125026382) (.w4 107596590909951330 209071910733549518 157279170694158142 266066607777196566)))) (.seq (.seq (.seq (.w4 202737357955736730 140012027772080674 165163686904401325 225958472479485078) (.w4 282392048980402986 233558897908845510 209075290892218750 202737357913659198)) (.seq (.w4 96621270372523402 319593062864720286 219909792485547297 114212365429968322) (.w4 93945144732354638 212168135477371770 329685686296842806 157278985902690850))) (.seq (.seq (.w4 370914645165515643 17381352560994590 211121265246726 5700050819940354) (.w4 91409142708502686 255091458912882646 415527522563721914 141657249289670898)) (.seq (.w4 201055070756475466 216527011876116054 216390483468686986 209633473521851786) (.seq (.w4 37937061876634131 32168611755790334 142789484488360978 70925076730230) (.w4 5699874737029278 20055274627204302 330843686605881354 150662232532521253)))))) (.seq (.seq (.seq (.seq (.w4 11188980556169398 2885593292538898 101235977417720082 103515487271586962) (.w4 159951456319380222 327534621726152502 150662936682629430 262409374224027094)) (.seq (.w4 108157878961635654 221879430306140498 245943792567258622 147284043017818710) (.w4 235390984929739026 11753524117969774 13159184986871254 6262820379492374))) (.seq (.seq (.w4 2895669103624354 208788721881656866 201048301939398542 214701234178037334) (.w4 266070825449232346 202737357955736730 101651326792176162 165165731329018730)) (.seq (.w4 138425132023091790 262407677843148670 101827354618300846 74663520417417302) (.w4 93945144750574202 209494136127294474 120543984633714510 202737358067277194)))) (.seq (.seq (.seq (.w4 64918305460525226 146758493516138262 357845996476889 214695564635865090) (.w4 123787950767577050 406246682358646858 424967508435079226 196693604483138826)) (.seq (.w4 201189266915667666 216108969837139594 247172141597662602 145323321785524486) (.w4 38352149212995847 28782901638799622 143345532123546430 29248742352422958))) (.seq (.seq (.w4 161781108213357893 41307408848589278 235390937748669246 369367464481457914) (.w4 323067382176612850 54536264360333498 28078045942711698 344180629822701762)) (.seq (.w4 415821126749454350 102813771161338902 157278466316374354 203020434947118674) (.seq (.w4 216249745980331990 120404600060057606 379082556023706130 143351193098588746) (.w4 145318962388999902 163332042289518414 209634860686841750 38785862249853130))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213569866593282370 56508019615006726 201190242186756098 362370404610414218) (.w4 124345747887689549 60451791677493098 424958643858116666 150663877520852234)) (.seq (.w4 43281809238334438 497059033192918 73688765007735810 214841971666390970) (.w4 120548262489954302 200905150633151838 329685686261459478 145318962388999902))) (.seq (.seq (.w4 163332042289518414 209634860686841750 101513690270206826 236373523256904598) (.w4 164882203361878042 147286040152845426 87191029661370774 101827672486776446)) (.seq (.w4 74663520417417302 93945144750574202 222018423971187722 245947245815729002) (.w4 208790448641740834 212449713533032258 157276469094455118 78184642023198050)))) (.seq (.seq (.seq (.w4 266069249348015694 163332042289521818 222202720909858630 288162878719724993) (.w4 164878565612264958 74098775251554902 415816011293465450 48624817264723718)) (.seq (.w4 157280923214228434 120404600128739338 379082556023706130 164039603886821962) (.w4 222195707246876290 110974385172585701 165019745390632138 246933825514311714))) (.seq (.seq (.w4 8950117359491618 24560162927478546 5981345403305998 154463991237640370) (.w4 142640191164193238 214842328148678230 209920025090660350 324721284996993590)) (.seq (.w4 150663975982537582 87193585215675682 74804266532277698 93945144750704714) (.seq (.w4 208789100065787390 329685686220298126 120405635203404342 100104575662101026) (.w4 103657152439983494 79448977458399322 232709924614644466 165019191258590210)))))) (.seq (.seq (.seq (.seq (.w4 154466173224815614 209914931123785058 216393949459979658 202738547666262014) (.w4 78186072287287306 164744798760801870 157947674834835254 345867242099387930)) (.seq (.w4 147004998952099938 219769561868085546 329685686216497246 153793138949949558) (.w4 314763964812565565 118715848921256210 210756667402029474 15985750299455338))) (.seq (.seq (.w4 499683258991974 208927050266127362 203020434957604754 370779516785596378) (.w4 219486819924907822 329685686216496974 60460006734672074 56371366695868906)) (.seq (.w4 62421472043139074 285349713802895206 121530525711670754 84798445005904010) (.w4 74950342795529138 86768189997256126 210756667402029274 71717795688165226)))) (.seq (.seq (.seq (.w4 208937490944820582 212449631926163346 214701234165190738 216390483468818394) (.w4 261283491685542186 116466677762168934 71754346031553930 421728188176072861)) (.seq (.w4 151088816956572058 236231570136830262 212306124104211518 208795379270881210) (.w4 329685686216496974 96621260621852874 325750456022708558 143911196870248870))) (.seq (.seq (.w4 404415638998419358 342774238472635834 52004454097553630 72651578214330) (.w4 48206371480862730 394702046381671778 427072343080774722 72130194237622346)) (.seq (.w4 208926989886490286 141658670988203922 203020018336731218 219486819924905934) (.seq (.w4 266067776016682974 164737922442667162 97893769091723466 160232914278881762) (.w4 314767134533821694 86909378463469258 74804266495969906 253718288966946254))))))))
def a11 : List (Nat × Nat) := [(1489,8855365007415681073169),(1042,930969599781064646020542505013),(124,88558539162204100438130694),(1170,1080977171205963793),(1092,179608231658716204478937202246028516989910689700511761),(509,179608231658702592685739006684469207261701821960888368),(1678,3310381952137906093884571097981891413559889136269115392017),(3155,23386814089927143842300684253613027198063298216000),(567,179608048614186003146384260954759599926382335717933073),(1802,7300652375007283506733690913496286324228182788701388472559534038437421376195348824108)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212027415165869097 253720913209399190 122937900597973605 72130194253876654) (.w4 219769561810538586 253722626876708958 239195763267932553 159536502328075518)) (.seq (.w4 74663885535126258 48636847597891434 79876266707451918 212308877171429650) (.w4 266070928570521494 439457834853147802 35678123708420371 164597455616813382))) (.seq (.seq (.w4 154326737052567866 5005829628302962 141375147363081074 126600202188168510) (.w4 94226404980492426 211179657240315986 394702720872159094 396387151017739622)) (.seq (.w4 212027419460841002 219486819813496726 203020018349576274 216390483468687318) (.w4 108020384046459178 79917120237932990 18093995112862169 370914236841529378)))) (.seq (.seq (.seq (.w4 60728752377244738 421732758021279802 96619273053344078 203159050732115858) (.w4 370779516773406730 202737375073212206 113514656560746831 320392330431892270)) (.seq (.w4 74665337246519630 164314722160289234 72130194169074246 108018459843823662) (.w4 209494131734024638 266070408789563486 323492320861856922 112662642297343130))) (.seq (.seq (.w4 107315687189056626 73118088188596798 209070033703733250 162589422039013186) (.w4 23015512436712582 70375491966422 62841210692245106 396394499996844174)) (.seq (.w4 415395868931066078 202738959914963314 214983069930296970 208795379267999742) (.seq (.w4 121536749333809375 415397269090144538 370779508196053358 266070928570521390) (.w4 196650213558920346 241307980908005354 216108974132238294 415808924423498706)))))) (.seq (.seq (.seq (.seq (.w4 316171081992417619 329546447706200210 216528948914231098 266067776022451842) (.w4 103098402002805914 156577209837623590 216247516909613394 203025923922405674)) (.seq (.w4 100563539142187006 147004161570180310 210757985917012646 116470830988990286) (.w4 145324489874673086 415808924423498706 153758143616718738 164739928326085890))) (.seq (.seq (.w4 320437487955418506 19250668716888413 19223344170211817 208795379388720018) (.w4 266067776025861378 427070187009680538 494065488039970 79874900718333482)) (.seq (.w4 439457834853142802 300546038499156883 208795379266684578 446361616765595339) (.seq (.w4 121536672024433002 421443187174084774 320393649238507974 74664834688419922) (.w4 394702721043994470 396387151201895782 212449717825121834 214841971666391122))))) (.seq (.seq (.seq (.w4 208795379267999742 209916670716743630 219484805416291566 439462868598198858) (.w4 398640789437719443 427077617323151710 123780916738067598 107321163272359374)) (.seq (.w4 156997446558486910 208795379264198450 415291204973169902 150099887955710221) (.w4 100701124174482546 123923153170139226 159247618532515870 370779289099112842))) (.seq (.seq (.w4 329685686216496942 48879286755467614 145311648220512278 74665556559855758) (.w4 121389972914642890 141658761182388254 266067776022452234 124485758652228762)) (.seq (.w4 103234708248792526 233418181861248370 212310694103557374 116466969820208386) (.seq (.w4 214985685672467850 143912462648324298 150250250451749074 123922891430103118) (.w4 121396011638133018 159530918922097042 415258636268281294 147284030046406686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79874930693841810 219767964189135122 203020434913171550 370779508194613210) (.w4 153800951608973102 446361926180213017 163049209985436910 202738959924793870)) (.seq (.w4 370779508194481802 73686136362702638 300557583111882754 10074774653867998) (.w4 151223073529462846 37659963323123034 5572112707289090 446357682561679502))) (.seq (.seq (.w4 203020434891675442 370779516785596378 142921120732747566 121392644548931102) (.w4 406559308886384010 95641695645929761 239888197874954042 212024730995200238)) (.seq (.w4 203020014054611038 208795379267737562 415391058727083402 23269277237715294) (.w4 394708866789738250 164599615970159682 370779100170227970 286305817821779758)))) (.seq (.seq (.seq (.w4 62984344935927866 403014779444330638 141657120451527726 214841971653548042) (.w4 147288153493149694 214985685498529454 72140639700979066 219306028708994442)) (.seq (.w4 74664701578911802 315184527986067534 406524124315719814 415389134597588654) (.w4 219486583653340986 79905910491520394 158544132944238525 162627191145827302))) (.seq (.seq (.w4 220751404231233906 329685686296841454 96619638177048191 159812213509917670) (.w4 137293196389486562 119847478359427742 266067926559034042 318139371012134847)) (.seq (.w4 417924406358912874 14003661706178394 157560301878315894 208931327807394146) (.seq (.w4 216109021308721042 141525166224517418 121392270755700682 156615701246975370) (.w4 45397909739611741 70392549672722 316179783493812402 154037269064777990)))))) (.seq (.seq (.seq (.seq (.w4 286334738794352870 121389972948201870 214701225588101050 370779508194613210) (.w4 73123186409281326 73678276399146622 159847629801984090 233135087708473969)) (.seq (.w4 96619556469673066 163049197375787622 209353394251305542 72130211334657666) (.w4 164737922446067742 153205437113995711 124355175385567587 113084854738684530))) (.seq (.seq (.w4 417888239626816642 158118995810911242 112100766093742350 157980981137181838) (.w4 156434556735000998 216528949106245714 370782974234269314 17944619351381806)) (.seq (.w4 19778236492753198 73355995972074 103243817682275442 151649267334974606) (.seq (.w4 261705991860719866 159812196291644450 72130194092009086 164739928258578478) (.w4 216390084038301326 329685686302484778 445509159350145298 311666013520464850))))) (.seq (.seq (.seq (.w4 74663142477991990 74683436566266 247213384929186002 208937478446460626) (.w4 219486502048700306 396393507882080266 216390444815160970 48636847597880290)) (.seq (.w4 279544714642128910 37655440866095486 93946050996932602 158263886517043514) (.w4 15270311739066442 116473304706777170 158545408606672718 203159050731984690))) (.seq (.seq (.w4 208795379255416450 158017449911721354 340658155153989377 212449631925904210) (.w4 130255614331785218 427079373979951955 84515780285501162 340696462034278194)) (.seq (.w4 208929597039777985 239154983732188982 134626873173150394 74945639667534186) (.seq (.w4 223004956439022870 74664104534543878 143905230780966354 9642066566906170) (.w4 212449614554005938 35100774 0 0))))))))
def a12 : List (Nat × Nat) := [(1107,225447784871316543073800329184760213644010206797349349894079905809),(3156,326692342468209022407421997935424635543563),(1572,23102370482109581029645658923353874648600930255176827662598161),(136,42206518431342756208864717010469486609),(2994,425900641853515076025985638417),(1092,326698158510089330125454093879955893387281),(567,2676371204709751299962563771491840178302328849),(1519,2854842507990305976158826407217268045780877356),(1112,628926134244467614865854898193),(803,74608114109995187343717864594553962592),(2463,326698158510020005483254112584561542430737),(1135,2676371204709670100998297596107221066775388177),(1122,212539243292619881267062871967810711370812952569716753),(2260,6021544245617718895458985741619452407763435572),(1584,5486565948052599492313572932577526569400369164),(267,4310807999489953697149741705123517607836102321522925698157249902711167082798765924356)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202738551898047533 145317828656174726 319406784653013194 318140242881748738) (.w4 209916447330211638 439456782475397338 300545540195782263 107174829486575842)) (.seq (.w4 151798414339018358 212308877098032398 370779473771567198 145321517935564590) (.w4 337148995225158703 345867014396645414 121540442951848194 15987236363636894))) (.seq (.seq (.w4 216529112069776974 214842328136095366 116466643543332862 151823282437168522) (.w4 9642066566906169 210723180508676530 151791787204742422 219768071441292558)) (.seq (.w4 370779104456677470 439453956428601134 152208682572091611 15552602862554087) (.w4 134626872051993574 74945635372566890 210765858632042574 162626868831784002)))) (.seq (.seq (.seq (.w4 219768071334461838 375673547401795202 95915813176151794 209916395705272402) (.w4 143907314111552782 159812239163330778 64248791958097954 232709645312656742)) (.seq (.w4 415821126749454350 219768071463183998 216529112081438814 216390483468686986) (.w4 153804301630122282 149678934088158425 319265781999538386 208932788096405734))) (.seq (.seq (.w4 208795379266689118 227054497603329418 9642066657486430 345620521632727122) (.w4 33284508683282717 10067113438157310 150237520379576438 91130270426140954)) (.seq (.w4 208513135570396018 66781323658858530 8937854878952402 421720087883876114) (.seq (.w4 73113681443755478 492592015280130 396387138100461590 5700059410006182) (.w4 153760059194278046 202879697460597322 214983069930296970 370779516785727486)))))) (.seq (.seq (.seq (.seq (.w4 153800951608973102 110974608492530525 210759287332474506 327150697757868234) (.w4 163049351827755182 90004392057049614 208513135587953182 66781323658858530)) (.seq (.w4 6686974177913810 73114596410076882 774071286958082 5993440030556166) (.w4 232709606652051634 212449631926030294 202738959936460902 214983069930296970))) (.seq (.seq (.w4 208795379267999742 345629498371022218 121388362301902253 162627143622668138) (.w4 266070408833865522 74665014227215514 116473304909686378 439460927222912818)) (.seq (.w4 4152063375346503 214841971666390970 300551278312101886 329541537720670174) (.seq (.w4 75088245458021670 109849400088666786 101546936412475974 219769561862444938) (.w4 145318155035417994 135884696171032778 304349614175358402 219768071517444846))))) (.seq (.seq (.seq (.w4 329685686296844382 279580077144125642 74665015216250914 141379850215042922) (.w4 4292495547498638 327147416657538770 147284030046406686 216528948916983602)) (.seq (.w4 261285519060965374 219490174298822758 146017048132948002 141374090642261754) (.w4 421727427984687106 209068638040297442 208795379268130622 329685686312705282))) (.seq (.seq (.w4 203021036424337502 93948877189486590 212315534331809214 392701610692777778) (.w4 63834499106148422 163054364040434198 216249707325497378 266070928570521606)) (.seq (.w4 400332220384879770 236240563685754670 62418921155364655 154041577039933214) (.seq (.w4 221454146719517906 76213793294456970 209211067798327698 202879276501505854) (.w4 261285750845150858 266067776025598054 409515397219558554 97887774620979517))))))) (.seq (.seq (.seq (.seq (.seq (.w4 208928085188741818 115442913456232342 19218855721769102 147002495133354718) (.w4 400334483871569538 214842371085773826 329685686216497158 147143971213348286)) (.seq (.w4 153757679944150390 209916395705272402 74664766085994598 145317832803561322) (.w4 439457834970585658 221316458839444191 76215764772520482 406391993924521906))) (.seq (.seq (.w4 216247473802776662 266072195475116306 396394237885621402 216109017081910922) (.w4 16683764299405322 345588112146366478 212315534331808982 117869933657003826)) (.seq (.w4 219766022816077670 16725987975434826 157562818836899409 219769561816567974) (.w4 157598922330019934 96479944400638213 221597933960628866 209213477067886862)))) (.seq (.seq (.seq (.w4 219486819924907838 345837727989959918 154745719725437326 261283633546464550) (.w4 266067776025598054 162034568084392614 106756130314854898 62421532360117458)) (.seq (.w4 406393093345052410 76211538551713490 345018440318521726 153762305434255834) (.w4 232721654234422530 216390444802976770 208795379268130814 415808924418507746))) (.seq (.seq (.w4 266067776143039034 74665015103923354 74949088625897322 145317862866881814) (.w4 439459290796071014 421441507844063707 16681754296267090 116466703437334610)) (.seq (.w4 370777399363311438 266070928570521390 396391570710930586 203018854533634618) (.seq (.w4 439459411101816830 62982145980662235 59752235934221350 370779473834741726) (.w4 146723845135767342 304353677067751950 264659765352009150 154329318294229574)))))) (.seq (.seq (.seq (.seq (.w4 141652434795435634 208795379267868682 396399353294298506 216390444815160970) (.w4 219768071524391662 439458994437560202 95635313193295931 150523758416830962)) (.seq (.w4 345018440318521634 216390487764834314 202737190450964778 37411048739114362) (.w4 37370766122748765 201757851869975110 424818146604818490 202734072293437138))) (.seq (.seq (.w4 261283839583655894 219490174298822758 396394238054043682 203018854533634618) (.w4 216531220958484442 424851802120726826 329546452108910549 75086029254494638)) (.seq (.w4 93393000935000138 209353394297309882 219768071524391662 315370938167793546) (.seq (.w4 164596807055909093 315327181319248754 370779508196052922 157143466957412142) (.w4 135890477377623682 161646336291966402 247218994168401842 329685686305893662))))) (.seq (.seq (.seq (.w4 232709924614508578 208795379268130814 87160549517104770 93241216790761066) (.w4 86241240544122678 340491820639268357 241156222564241174 388799962558303194)) (.seq (.w4 164314726629446042 345019075973681442 146024187373758006 232856692154896442) (.w4 157146370107574010 493648524155594 236240564058139650 216528948917112866))) (.seq (.seq (.w4 216108969826260610 208795379267999746 219769561995481362 164739928428453258) (.w4 371347172968214730 109855129602695518 202737375091560858 233099818584446602)) (.seq (.w4 107600276334129486 209353394367439922 86908270440550350 121108369089038414) (.seq (.w4 116466969820208386 432420830573206922 154049484072879202 158264230251267074) (.w4 326871499133489686 315080259326518010 0 0))))))))
def a13 : List (Nat × Nat) := [(925,25944731777817892016115944216203382798738968895492),(761,58035302264470129896562716),(2268,36225661747544031259392906872689491985),(1092,4868181911112309114155684090740753),(2455,4868181921993084370173852838658065),(2889,49267084785506718104936465),(1119,5352460635512116461073433022720213776116989976),(1714,3306349715828380492363509281431569),(2240,21742468639991229389349244836677765147817288007724),(612,39216688471285568445516123038718984236),(2945,314474552821388089123465027626),(1678,39880146295063826846239709800706736145),(780,1739038342133770747980887262047935471964083115129820020190236761210897),(2238,3471797516667512750506149157172638481499701843657776923373733721319899543439568799046287579468983350050394756229334088808503608234784054951886929931)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201609104329089785 74804270852538454 141515326375788686 392450182364859822) (.w4 208505941415890158 147284012935481022 415819477420153378 5981908062111494)) (.seq (.w4 48626273253523458 236240040066877066 212027505298054402 219486819813496726) (.w4 202738959919944266 370779508194350726 153765767236884270 316138793803785822))) (.seq (.seq (.w4 446353645173681766 163049209953059882 216109021308719334 266067776015640874) (.w4 213855296161293466 20239133695217974 329959348733411389 196682583816865034)) (.seq (.w4 70392368661850 4161404555690162 214842328148676538 63235966562670558) (.w4 394708355688630026 233421862683611194 212306210303969438 266067775888363610)))) (.seq (.seq (.seq (.w4 151470108452398234 316166855779751870 370779288993333822 345583340187621166) (.w4 18517040927411438 153762915199420418 50747968860951114 227081975558635794)) (.seq (.w4 48204241359809490 214983069930296970 146164619063698586 62839441329295286) (.w4 316178872955633822 156575083735613522 164737553199071758 208795379267737610))) (.seq (.seq (.w4 236238420803657098 123181052612120666 74664104578462078 121398249336680298) (.w4 156575100943533758 18511345939984086 370779392224857326 147291842772539182)) (.seq (.w4 236230311665535022 270955415471466078 74804253612513970 96625792755239582) (.seq (.w4 162626963512562074 79869089571869254 141658657977206786 236238420685427274) (.w4 424969531473692895 202310141704603386 50736017392867638 141652370089509138)))))) (.seq (.seq (.seq (.seq (.w4 396394237988247510 216109017081910922 145313121073436682 415808924423498706) (.w4 152211843940391223 116473893243650470 227087924095684818 329685686312439778)) (.seq (.w4 214841971833903574 370779521080563718 48636847597885230 151622429445521422) (.w4 227121493762709814 152914895442349481 152208081271722142 93946051036914330))) (.seq (.seq (.w4 427069826186675950 151503908493659374 415540304468843790 424961624353085750) (.w4 209353394300196658 266070821106423902 400334995051193498 396394237824408266)) (.seq (.w4 216109017081910922 145317828656175114 415808924423498706 279579871082547422) (.seq (.w4 330102645943382398 50738143179641002 116473304706777522 208925387874177238) (.w4 329685686296844178 74953266375528482 292390011285473938 209913518192924518))))) (.seq (.seq (.seq (.w4 266070928525039506 109712939435798730 162626877366407642 70582008893873322) (.w4 62843731893227578 28640948611253638 11053895184488054 401594575774753126)) (.seq (.w4 14003846104286626 141652756626211882 329684127223713874 50173865945137374) (.w4 214706383660060706 400332276393514630 494709410835410 203025923944689194))) (.seq (.seq (.w4 216531220958484442 79875888557533482 164737922693536314 232994315950916471) (.w4 209353394516462266 212315534331808366 117869933657003826 212449945459300198)) (.seq (.w4 31315389726961866 121535610986890318 36816384640225438 444524002298757574) (.seq (.w4 210757985917012450 31181340303497038 147153446139789858 69747470851189874) (.w4 499682977973606 79881214491695818 212447931245992506 216529653298305126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214842328136095366 208795379267999742 153804301742710154 209070330205120101) (.w4 153449594293131070 444522705038410126 74945639786423902 210756667402029678)) (.seq (.w4 209913518365159774 219768071517706034 236276469744737674 74663580701105685) (.w4 232993834786555982 157133833241693230 208932010708111886 236273119726211002))) (.seq (.seq (.w4 208927140297121301 36392896821233887 95638233757454834 157133493869938762) (.w4 202736675002454542 145318666023938346 147004797042633818 2897374592667887)) (.seq (.w4 444526656408981498 370782974230861618 72140154182113070 401607274788401354) (.w4 2888449404503050 232995844883288430 210757985917012646 212450447916996430)))) (.seq (.seq (.seq (.w4 208795379203381350 72140154182111318 118437396678029514 91137352857753894) (.w4 209071923566940474 75374986222966786 152528073493776954 222860619775419245)) (.seq (.w4 155595839968971282 125188283104178522 117870513458448954 427081478559696970) (.w4 212308877258460398 212449619040737082 266070928570521610 152537664244884634))) (.seq (.seq (.w4 345619942007058881 315324634143202621 424402647267477934 109145270290292194) (.w4 84515780404645886 91130807534422090 152494031614057198 141658765480237626)) (.seq (.w4 202736838273603686 145315947422227850 236276469679074394 319126608055443865) (.seq (.w4 401601224188309186 151651762911117394 75367736185654758 74665629276768878) (.w4 155307372883286670 236232712630768018 208927003006275618 209353394297313170)))))) (.seq (.seq (.seq (.seq (.w4 202739050109278102 329685686302484778 218645426296697034 123222472221461030) (.w4 123782441599181762 209209143401056826 216531014793238318 153582575129795978)) (.seq (.w4 141656635063215170 329685686302484778 111959478955317319 92538727691133890) (.w4 9500891088488550 290134122700408918 5988015601552526 119850016615628814))) (.seq (.seq (.w4 91411277564678178 151648348241854546 208929579761996094 141658662398400402) (.w4 399489732625897566 155349063980879086 144045109275864257 370782420199215622)) (.seq (.w4 125055086396544814 226527546945376602 75367736185654758 212168234258601786) (.seq (.w4 216390487767980134 226562233088675054 36425332055937281 151367848095720513) (.w4 142640238408567334 36383559239670054 394699770004177066 444523791635653482))))) (.seq (.seq (.seq (.w4 208795379270881210 329685686522154222 143908516619789163 9218462642810714) (.w4 446353263051997582 152212569378594618 212308877207610218 212449627630933818)) (.seq (.w4 370779508196052922 266067776193238830 302625525315478682 319126015204722966) (.w4 322084543267540842 75367736185654758 266070602104117050 87196478733001882))) (.seq (.seq (.w4 7252333669585070 159533079150660218 143905183514958306 9923472920739850) (.w4 144049743879285926 427075019017228322 81841128047840170 281277492098699546)) (.seq (.w4 212308877214814534 212449627630933818 261282701411559722 266077791889332326) (.seq (.w4 222827605641208986 156298810088169226 92257050832211434 95633406402693218) (.w4 75547961557584498 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2818,1272640446160726122747813666827),(3158,36225661851540666667348456190494752812),(1092,594260487196326796161582497809),(567,1337047785504451885368146624656),(2455,1337051413610202405002263421072),(2838,21924832926677463601480756205143009014802236637201),(1553,5517293309642706029023837093502988),(1609,404097897689490202286450195181701889840244960663248936),(1103,1471350633748236611821044473787726193094405636641503117329),(581,49328523931638748927454021561062225666014702018600),(1158,98740669576536193918097665302329163655422592687353276805222334504),(536,36980210282903123316230261299812990567403801776077918566489493995453776443620465235816067776695861288)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91130807282899237 209071923834851866 261282701412603710 219490174298822758) (.w4 123923505375384091 91130807327332834 159249297877831542 209070278691590682)) (.seq (.w4 219486819813496638 329685686216502362 81842506839527743 95633406182100242) (.seq (.w4 155176651151051426 155308592403255662 141658765478268142 329685686312441958) (.w4 95600679944793178 158550287864237886 155308841515815282 26107626601655386)))) (.seq (.seq (.w4 141656974414775054 26148175499301450 209068406059763989 65936575301392190) (.w4 394703227857995106 145315852728872002 74664156400523742 208938423096248598)) (.seq (.w4 208795379270883218 156153047359630202 202737362203128158 404376487321214346) (.seq (.w4 146017242324468758 76219638839707066 443116897893945294 161921849857223118) (.w4 65664541893925454 34834652277704474 492591946727594 394699770048873818))))) (.seq (.seq (.seq (.w4 145315114025692226 95634763719973342 209353394300196658 216109021313701990) (.w4 164173834446383402 5428454510368386 214706383790084474 72415994215339658)) (.seq (.w4 25826155970630238 391606384366650102 443112070522767639 123499914222178550) (.seq (.w4 91981687760424230 233282216115640510 92116463668894178 81841128046266462) (.w4 157419727741464926 26670542195064986 209353394297311206 208795379270881210)))) (.seq (.seq (.w4 202737362163673978 435479472247741834 152773801493201982 11763625522832766) (.w4 212160691901910 232709606652051458 214842328148672934 208795379267737566)) (.seq (.w4 164734026912574330 118575101708832762 229233178596806558 15551580899321441) (.seq (.w4 165439127535816950 143904389077479822 123782918340418022 147006695545703022) (.w4 208795379267737610 81842403814615930 266070408789045598 26111608164263066)))))) (.seq (.seq (.seq (.seq (.w4 325183340962028003 443398119394451258 232719987715539366 394699770004177066) (.w4 119279121325166626 208929605601527882 209353394297313170 216109021313701782)) (.seq (.w4 202737362249656618 164734026912574330 23263986047061986 394708793775294218) (.seq (.w4 117874078346456130 165439127644473426 152775261874627614 344180870341922774) (.w4 300546038502857174 212456808838664158 147007004793311162 214983069919418378)))) (.seq (.seq (.w4 391608433277999102 164173834447429086 81848910687311490 233180245021491942) (.w4 344315749231559317 210758823737109458 72419992710745366 261289075061756510)) (.seq (.w4 346148205701566762 425386160602946230 212447600491562014 147007004793311162) (.seq (.w4 214983069919418378 391608433277999102 164173834447429086 81848910687311490) (.w4 31607773902778570 394708789474696166 74803303089346 35678124049766246))))) (.seq (.seq (.seq (.w4 325176254065872150 142363943162029670 219486819813496726 269026080920506450) (.w4 425383862551123790 214706383755349970 72415994215339658 164173834667627102)) (.seq (.w4 391612122557388418 37237818874769610 216525100431255138 38633743005095934) (.seq (.w4 370914168138311998 17382400533014814 211121265246726 5700050819940354) (.w4 154600584294105246 157417825070951546 203158930492305210 214983069919418378)))) (.seq (.seq (.w4 152778753641224190 391607088684138578 203190545723894058 322786474118681029) (.w4 123223434345647978 74663885530402238 394570581833224798 394698936915407222)) (.seq (.w4 34552524600706906 5559321916145686 214701234174105394 216390487763785690) (.seq (.w4 209921914822928682 261285334184955118 90005332711905382 215021759043539190) (.w4 161920758913769569 394702721061171050 212308877095142746 202737362249656618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219486819924913018 214881021555182078 147285395915477593 314763153065578950) (.w4 391610181065182654 161919642173216727 391610932875300858 383862588414143439)) (.seq (.w4 395265730883291042 146018925941427630 394560200989542478 353576794653662) (.seq (.w4 51581773438582798 145315938896522194 105064175439784406 65656149494138954) (.w4 150806775040378302 141376959781605754 344173680520397254 121529568026630614)))) (.seq (.seq (.w4 158822386998120746 2889780941624974 391610271287150870 370781032732103226) (.w4 216109012788389018 216530812924008074 209353385710262066 219486819813496642)) (.seq (.w4 155697455510917706 81559867963415654 161503455548736570 136590725555887558) (.seq (.w4 145174333869206174 291544907755493746 209071923556453614 144190043108480830) (.w4 142503405113509934 119286521253923290 212315534339804550 75087279087097650))))) (.seq (.seq (.seq (.w4 87329907315902894 86907681949945138 393290913401313831 388378312948658106) (.w4 235532306442813902 147004629869594742 216529614507803406 145315869938358366)) (.seq (.w4 208931280575082346 429473565060138319 433014906978512914 289990756778974373) (.seq (.w4 268180212685669258 446353031247630890 235953393713614118 266067776046047326) (.w4 308285470434734098 142920742672997834 141092959291508046 75226470408982034)))) (.seq (.seq (.w4 87189539144271958 73676914954408018 144614467488256550 121812730967165402) (.w4 119286521292851518 164739606196596586 330387389587299543 289990756563754150)) (.seq (.w4 142919973848944722 440586392306943006 161500354701755478 146864003721141414) (.seq (.w4 307132259915334330 212307335416193030 288480384254941078 215692349409274793) (.w4 145312296633311582 270713147190642010 42573577855897586 27518579480797286)))))) (.seq (.seq (.seq (.seq (.w4 58900736174426158 51871421979765706 300546218495510450 143907378266182074) (.w4 291687316021781018 208932676683892854 147007004786497426 144612118072068142)) (.seq (.w4 218889854797680674 439459495931261130 392495082051770455 210725873859762241) (.seq (.w4 439459491628691658 80480070077421651 245061719324690773 439455368492069066) (.w4 83717032312605011 83785254978267385 168968769105277130 169136437443596995)))) (.seq (.seq (.w4 439563526435320013 439455858047292094 80339332588931867 224380841909101757) (.w4 439459680619966666 224032308333549827 223533161393756389 439459633374539978)) (.seq (.w4 226424845637818583 225925788890110265 439459727866048714 226706320614791471) (.seq (.w4 249991865039132953 439459732183429322 230224757826951475 230293010420934933) (.w4 439459839539261642 231632132711815575 234229446731962817 439459903967441098))))) (.seq (.seq (.seq (.w4 233461720062138835 232118474600946197 439460002749722826 232476557642734127) (.w4 233948049064663561 439459878197375178 238669007136135611 239155456392895097)) (.seq (.w4 439460092950589642 239372694578567811 399173997832772233 439460136049291466) (.seq (.w4 240920806951918251 399737037980506845 439465010837696714 244439244164082791) (.w4 242111158396721985 439460251867132106 242609656813755159 243799887997901521)))) (.seq (.seq (.w4 439460200329097418 244298506675591911 245911049107479341 439460354949886154) (.w4 245283669094996855 244925938228599645 439460324884197578 246128094025915227)) (.seq (.w4 371026981198044233 439464134637629642 403754081130686775 255622219271838773) (.seq (.w4 439465152437399754 254290868358130923 404944784611155081 439460647155773642) (.w4 254713080823585927 253370501062532225 236040394 0))))))))
def a15 : List (Nat × Nat) := [(1628,3138910069539879537850632418909715965067528949602897100896),(20,37781625380352289308549131),(1525,222161998231744718277984411333986223645100331658103193827852157016),(1538,8855171310844557991953),(1673,27019177731347660471303321781086415211206179075264108128960577),(3076,56162479250145731694386966254626283537),(1845,49147597985842737370560225301551823464513371906065),(2049,5642673889692012239567306418594688352461062190),(2135,2685171663320210216349584978924814568247612027413685772305),(1833,952388589131628097656592258840063112243697946705086603885758559299997374387445777),(1555,14905924073644836954132),(1557,14905924060450428985364),(2788,73148055830988076964560980),(1552,212216616927366),(1497,2098810481893097684),(1556,14905924073644568518676),(571,122713866609000723063554070),(597,123921759410949423795093530),(1741,15127312027425784955035),(596,123922940002570141206396954),(594,123922940128672030284398618),(2622,5977366650298422050820),(595,123922940128670930772770842),(1200,9405527),(1201,9421913),(1202,9438299),(1199,9389141),(710,131177380472073041120346162),(570,122713866717090412655329302),(2351,14979720058238173110406),(1594,20144934528258145886370),(1600,163818377835882699869044898),(1591,8012151028360332564932439682834574),(1593,73148646198859336565498018),(1588,1000374033852476421704342642822),(1589,8519612358002038172137523823001749),(1608,70730204155726176526647368),(1614,1089999767315521671),(1605,981902380337045667),(1611,579425459663930109000382218298),(1610,19849678525692216688774),(1606,8929278093848753750154),(1776,68463436421160738987069487996982099996),(1612,163818377835876102530416778),(1635,10993566184340401435744508599910410),(2629,729656807584219140),(1636,10993699906952806862212549305663650),(1637,16012863829356511125666),(1645,8929278093848888320162),(1648,14979720045044033577094),(1664,958242970588577231590924083360),(1652,9372040492811395113086),(1658,76775423603653980642590766),(1669,76933979148886152644883912718246068363),(1649,563575727059092794664533481779614727618590),(1675,1193515046658369789748305379490),(1651,560853468083160467749486255086618641776668),(1666,7849891747601962709336026227425422),(1662,165027303655497329043751074),(1646,76775423603653430886776843),(1695,5196637206985099932980275996979319214754054174),(1694,7849891752437629085289300647755882),(1699,599228873109168438146468520074),(1696,599225548489296449681080205450),(1700,8929278093848887967817),(1698,8929278099346446106762),(2836,2314983263134040137),(1706,40047557427750552392814410985768583241),(1711,8929206034056162328649),(1719,15127312012032487940234),(2840,2314983263268257865),(2841,2314939276024561674),(1736,19849786623078793060514),(1744,601687352722145379938192063743215619096634),(1720,40213974665401206733503410170231898158),(1733,15127312027425650729098),(1723,73148424783885057364951240),(1716,329429556942625548499865393662451940114462),(1732,9350705859307162089230130201313296),(1721,8929206032956315156618),(1735,19849786614282297032842),(1739,76933857449474956930790053253546557516),(1747,599232500292496197248402129030),(1757,958238738720938208840843018385),(1742,7849926415061624681192850090827921),(1751,2631787416473590241105389472747720079156756556),(1740,61661563209976355000238214),(1750,10912555408724035566951272275001478),(1748,133897205473932806811041930),(1810,89395653908267299364487340474949001350),(2636,5517216548290264019891539729850382),(2637,45197037963593842851010041911357587462),(2868,162609451917151490127249487),(1805,2098810482228625563),(1816,76171255855268692208746652),(2874,329431218376208214094846755801557555527684),(1806,1112499069995573252),(1826,16012863827157353652386),(2877,40213812391267888307340755703882702853),(1825,291315937762167177452831619417997809074180),(1809,634355127805798331662631468885254448726154),(1824,16012863829356376907938),(1800,163818672992797826517385391)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 266177505128684573 439461347106205898 284127215917244179 279970650865868617) (.seq (.w4 439461433018396874 278356978889301859 280533441905499829 439461269810163914) (.w4 280468041216597707 407197168540393129 439461325762703562 277653291446869759))) (.seq (.seq (.w4 277718696433360569 439461231152836810 277512553958383271 280252005583494873) (.w4 439461394363953354 281312466147516223 278844763843927893 439461342823035082)) (.seq (.w4 407694730808303375 280674145034116757 439461304170033354 278779191354760939) (.w4 276311364499480289 439461291281068234 283423528474812127 287429651849355001)))) (.seq (.seq (.w4 439461518924689610 289897452945186739 285178058194100153 439461583347101898) (.seq (.w4 407835468296789999 294185467902238845 439461755154182346 297638014811938959) (.w4 295029888537403513 439461918363726026 298482439742857511 409027387249205493))) (.seq (.seq (.w4 439461819685646538 297356539834966219 294326162440921173 439461901183201482) (.w4 297075064857993495 298974098739244397 439461841057984714 297919489788911839)) (.seq (.w4 294044816313229517 439461862528233674 294964002530697459 293059593765200021) (.w4 439461836757512394 297778752300425435 294466964353786001 439461922658169034))))) (.seq (.seq (.seq (.w4 298341702254371115 294748477985202357 439464168926326986 302000876955019607) (.seq (.w4 301363423405744573 439462047218643146 305237839190204831 372435799190610313) (.w4 439462000040194250 301156452024099187 304318914956173761 439462111645905098))) (.seq (.seq (.w4 302986039374422491 327259155622863325 439462017177989322 303830464305340803) (.w4 308682073447932629 439462373642973386 313963563476361935 314170844083725021)) (.seq (.w4 439462154604753098 312556188591497731 314874475690926761 439462369353773258) (.w4 312837663568470731 313607679381938709 439462141719326922 305378576678691319)))) (.seq (.seq (.w4 313185462621905425 439462433776709834 318326425619440391 320081878724190997) (.seq (.w4 439462605581824202 372791833663677351 321770784419029833 439462631353200842) (.w4 316637575757603775 322896680030905157 439462446670655690 319452325527331603))) (.seq (.seq (.w4 322474536285315973 439462481030000842 317341263200035635 415079820802990997) (.w4 439462511181017290 318889375573386063 325852283250484145 439462884760072394)) (.seq (.w4 328881737255920811 324163613778846809 439462747319546058 324659612601328683) (.w4 415924348812338165 439462738815070410 328459524790461475 328104302107501693)))))) (.seq (.seq (.seq (.seq (.w4 439462743028248778 331837224514135079 343163398045115689 439463241258479818) (.seq (.w4 341829586196669943 338237568772810009 439465543356362954 335777874191756887) (.w4 337534104669332969 439465547650674890 417687092490841691 336692007611477601))) (.seq (.seq (.w4 439463258432319690 340422211311805959 342178192676955393 439463056573968586) (.w4 341266636242724171 333593360506103185 439463267019370698 418250042444785167)) (.seq (.w4 336971077406500257 439463245547679946 343096223593047547 418317392920520141) (.w4 439465577790681290 331696487025651319 339926684921046545 439463120996380874)))) (.seq (.seq (.w4 332396906097845639 335000597950702865 439463206891139274 336903774099645911) (.seq (.w4 419161633167058209 439465612151206090 334933449260838551 337815614005782025) (.w4 439465642140217546 420783317237542579 331904368911918349 439463039384531146))) (.seq (.seq (.w4 363503159423575355 361882300040161313 439463846866301130 363362421935089707) (.w4 362867479638517809 439463980011204810 364910534308440231 367933771521271617)) (.seq (.w4 439463902706512074 362799471981144159 360756481737697389 439463829685383370) (.w4 367584546589681691 364697174361319573 439463945653170378 362236522027198599))))) (.seq (.seq (.seq (.w4 354000996397295645 439463872628764874 359562509745956931 366245192243947581) (.seq (.w4 439464018669056202 354777435137419467 361037737671075745 439463954239697098) (.w4 358718084815038607 360615795788949661 439464014368846026 363080946958117063))) (.seq (.seq (.w4 368919324781783213 439464061621219530 355903335045310707 363148705507125065) (.w4 439464001486303434 368147496543627451 365682169276082169 439464031553433802)) (.seq (.w4 364488321842981079 359771018671499093 439463670770675914 359984722211415943) (.w4 355267848540858597 439463614931906762 356184810022283091 359348849156106109)))) (.seq (.seq (.seq (.w4 439464044432437450 355058910114392291 358786045231572997 439463593460347082) (.w4 356747759976228671 366667451953653865 439464027259384010 354495960160446675)) (.seq (.w4 365400595515123613 439463687955787978 359281034768983959 359067460078741453) (.w4 439463992892567754 360406934676875443 359630422917064665 439464005777993930))) (.seq (.seq (.w4 360266197188389055 365963798871615625 439463911294611658 363784634400548967) (.w4 380460138129336809 439464465358893258 382221245392267883 382852550877325685)) (.seq (.w4 439464349397004490 378702808180107775 390874750922336781 439464770311270602) (.w4 387147057489292167 384119394430954037 439464340808249546 381939770415294967))))))) (.seq (.seq (.seq (.seq (.seq (.w4 373986205075057121 439464332208877770 379406495622539759 374689819502389661) (.seq (.w4 439464430993780938 388695169862642251 374408348820646305 439464628562014410) (.w4 378421333203135235 379193565158648357 439464267789217994 388132219908696499))) (.seq (.seq (.w4 384401015436552893 439464413822955722 377013958318271035 373282457503738281) (.w4 439464624265998538 388272957397183231 373845901378399093 439464473942667466)) (.seq (.w4 374621421014002291 378068038913960833 439464452471763146 377154695806757471) (.w4 377363986399963693 439464645744636106 387710007443237651 376660191584004553)))) (.seq (.seq (.w4 439464525484896458 374199208548543139 381023182572038721 439464482539286730) (.seq (.w4 375888058410379899 374267641397062077 439464370863845578 426975766730942995) (.w4 427608717146795889 439465869857108170 150386267826860235 15979926322228450))) (.seq (.seq (.w4 336442034776514958 161505641687090234 27518579365320594 69179766293202114) (.w4 428092737071812690 68756484376570941 147002417786069246 290695608320565503)) (.seq (.w4 212308877196985374 24572137347653703 48215803468886251 258081803959994414) (.w4 427221709116612705 203871482941474234 43700568599239694 290701157020533386))))) (.seq (.seq (.seq (.w4 145315938767151110 119279121325173206 208927509529430862 163468841277003666) (.seq (.w4 142360996935047178 146022511222427662 266077259173005430 203871482941474234) (.w4 147006785739889678 145315869938354222 51722360579230910 31878339373270958))) (.seq (.seq (.w4 118435499308549190 291544907854192606 144192255069326574 392137539695086982) (.w4 392201035476042190 88887223740992833 268178786842251342 266067776034648462)) (.seq (.w4 144190042953296778 219485101763265294 123782243921104910 86773532939456418) (.w4 164739838038181962 102253660463598807 74804270832094958 281940249526864362)))) (.seq (.seq (.w4 442280616207395762 227926160062225190 389638065339311534 69314795769366362) (.seq (.w4 775230889198414 43563155351339022 252702919967835342 446353937468169382) (.w4 235953393717153062 432987002669310046 30893225211135554 115615848854258454))) (.seq (.seq (.w4 145315174098608198 73676914954408018 164739928323068454 118714719409737678) (.w4 119277299992432062 32450348742380847 42995309162737946 29802492452341594)) (.seq (.w4 38078542647210033 322791035387714966 23011917256135098 144612113684561926) (.w4 430560214120728130 161500651150050362 159676531266495218 314798921633306422)))))) (.seq (.seq (.seq (.seq (.w4 161507669179961813 142503404996723782 88879870927482831 430591347262957946) (.seq (.w4 237639645023372346 219768024185639466 90146710080264286 74669653857705123) (.w4 88878431947917390 430591347262951894 208785255864009798 227761582261606502))) (.seq (.seq (.w4 138842533808779386 163191330607662750 123360177596993558 219485101763265294) (.w4 142359678308388910 219345824800217651 74664701540896062 124626823432047762)) (.seq (.w4 160654289161227714 237639632131265066 142363840400000186 27518579299391370) (.w4 219486721049561134 124032783298400842 163610446496598098 160656226001952270)))) (.seq (.seq (.w4 240319623014453810 144193427489489338 216529614507803406 164736938959902814) (.seq (.w4 135890150924323330 143630868386614098 42015141798941142 15558826428671410) (.w4 257907887957938410 73676914954410086 164739928323068454 102253862217096355))) (.seq (.seq (.w4 75085745787047582 110839561813428714 142503413700823270 288061152440289438) (.w4 217254481571709 15561609298778966 201502932688372494 56513323940523449)) (.seq (.w4 59608534830614450 62418049114736199 62988940283287962 56506108057159270) (.w4 144191765239629470 35678136630182670 210756675991930471 209913518077978214))))) (.seq (.seq (.seq (.w4 152356304805106206 147007013376431710 121531809867960322 164739928274043982) (.seq (.w4 57671633493894018 316461482016189513 634789776394214 43425450109763590) (.w4 37235182505362630 331543177926345146 331511803366414705 74665698011320226))) (.seq (.seq (.w4 77620094477344886 163891006497427862 209914892491231782 163188671969171558) (.w4 117840574358163410 118722626506131538 61019818139393282 142500415747988866)) (.seq (.w4 163891006497429398 219767994144854566 163190145115689006 163620487990386051) (.w4 103656314963166382 76217693161852914 37089201070213330 163189518076019734)))) (.seq (.seq (.seq (.w4 438620556928786011 261398086628085842 59751196398390234 251576443477266486) (.w4 105345207771270214 204002586615810130 395828620744660838 212449631926161486)) (.seq (.w4 262512669318382186 265370599962906550 329857936069300630 373597728131324909) (.w4 95915813205386186 210756667402029138 394423681051340650 209494140378486578))) (.seq (.seq (.w4 219765932621764502 145743429525377570 205979584568857070 163890873236788902) (.w4 163332561979774798 76693276792814 62980032522290938 251710937101828270)) (.seq (.w4 325140722874782246 39059358302800382 145743429637702746 273385116180325403) (.w4 119032362584184678 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1799,10993685042302348602320591099502726),(1891,1010281180981071260793791807641),(1988,17193455471517150904479),(2018,958238738720938208840843018382),(2002,181107641318203778251229753347380149961002312122286222),(1989,76473819446135220530856074),(2008,9777275266155075302229250838020258),(1977,49693620557155497707936667231765866976188107554846),(1965,65893320087464370697748614),(1993,381669878347033889765476088482647107581834596742840346),(1970,626470807528364484822270492810),(1992,348489191284500923883322013945576264122502),(1962,329433378878925044800099883678644757938288),(2893,1292482548663899065568824442966),(1983,14979720058238575763590),(1972,6043842271382653888119326249333173669868953676),(1966,116972502325815819349180578),(1973,17193514027658289864916),(1961,1342004383172950052572663087266),(1971,20280587851874177823983628520573368742169524027402),(1974,91388623676617395291433599579846656010),(1991,4616534682000735831847168453618201127360184324),(1999,586689174622996009477357692333292883910798),(1998,23295381053668980834990465882565607700016477093934),(2005,2698718240108501580290897400107989250895822993),(1981,283148163264261967047023539652567160111120),(1987,7849926415061624613612464179880032),(2896,992901059119943571788149112911),(1957,5132046388762196467864091940683888),(1994,17193514027658155557023),(1978,8133845479937613273203803702804510),(1980,66632462188980089590890034553748045854),(1976,153240793459114806697631904),(1963,1342000150641183192878173888652),(1975,9113781563382935691398),(2013,256202451402969),(1982,64306353803258401749955087416096432281),(2042,631425892120811473907729293469),(2028,381671340473090724765395917886044821074268367835381886),(2059,694253461222102428914603969957133813014654),(2030,1743016764340691101),(2026,381671340473090724765395917886044710357763583687016574),(2043,1342004080941495133519253594269),(2897,34230906983527213594180552817861861390),(2079,7600842273773604429962),(2090,10912535595637892256393116041560094),(2083,8276223434597267809821017330909337),(2114,128656350658698),(2078,1089999767315488930),(2096,4908939881913102201520749563601034),(2121,599230989208950080970738098314),(2120,599228873367454390273277755526),(2109,348489357762558568364599522157567734235248),(2906,1089984923035779145),(2098,82583198165640411313510249017178865740),(2112,631417429750718593404580741150),(2069,256202451402953),(2091,5192896089523556981279949128286342),(2117,348491517778339085354931702071388141797514),(2110,42374051258479548727707177126018171022),(2907,40213325556487926291417725930679885903),(2124,23386724915534554746571761533907923704288887521414),(2103,10993665239493144818286588343713868),(2116,22107777147089190335110261911041900682690669133958),(2099,5132046384832486505780301012222086),(2089,9107401140912893588661810677104670),(2108,526799644198378122954046102649202942263392),(2095,599223734657845168868039057546),(2085,4766906061284709191277300495392907),(2082,68009493674111083662622854),(2102,8929278093848887967882),(2115,1089990970081296522),(2084,8929206026905981108358),(2092,71031992879762118368379014),(2122,8670897566128763125837),(2119,6066437048792420799552133760054489739286536349),(2093,526799644340406989706477301596865617477752),(2094,9107418480537031355647955175809144),(2645,389124995121346344803284801464091604034278136962203652),(2145,10993685043209116754007857818738822),(2159,40213893468904961917921818760388362284),(2141,545853129846417271666671506727098324713502),(2151,5263525800547211919098644914037327069004890252),(2168,2854842512975215233642375898266072234348224646),(2146,348489357539424824416457161700009770532960),(2646,729608980237770756),(2140,42540204765381512742286907118994931808),(2139,8133880149512748013083263658877024),(2160,1381605466780051575118796750872),(2162,9736190503969989652960993137131616),(2166,52594250609964166553878662),(2152,653384684916115832706581557919188985626736),(2167,42540427918933106234170505637366349962),(2325,42540468478795112181154883575670194310),(2144,150218478910078232619647072),(2158,42540204787665339774853581564869320842),(2229,5132048863735580610862173616595083),(2193,4616534682000796713738300508620120666490847236),(2227,5132048863735580610862174422032523),(2230,42374051290665989675331070881885864074),(2231,5172613682640652496806411630821515),(2232,5172640919739368414401717760966795),(2176,526799644462118779698158359049495987478690),(2220,599228872887753458918660243601),(2218,1449266640920072318548446608205391898103583603904917665394816399310986),(2237,20144934519461649858698),(2226,84411170655671500765000116159919702154),(2222,348491185126464890998382910801144703926368),(2181,23295447966798098657693410955727680806425122095134),(2228,5132048864642643991527111710580875),(2173,5172640919739700536860935659274374),(2169,64306536349912915270695221534813036697),(2180,15127312027425784946826),(2225,599230988729352755500247294090),(2241,15127167896844412084362),(2261,22107777156617429037604801042713629454228218011678),(2245,8133845482053049192774290931564684),(2274,39371899064312734810613931913709355614917400551454),(2281,77078282355941434398621834),(2648,45197037963603817669613483319460216838),(2258,42540204787665339774853605204503560288),(2286,633896029912437545458914639998),(2287,9938979941613751138955867395997834),(2249,4794978758371317030055851965661824537934774406),(2257,4908927502512709356731799581245580),(2294,77435806576818512771612929396854292504),(2244,5132048860713007807408570558070924),(2269,1819570808160452757),(2273,1010281180980963161208125571096),(2291,9330534888487333662012396471943306),(2252,42041744306579877582842972975796600966),(2254,5132048865549338356238083591610507),(2277,20292508480848493035658),(2949,329427396500954053585917688339883122311247),(2259,8742317770162783705356361209536542),(2265,1819570809771098261),(2284,1819570809771065493),(2315,1025076619329236452476762333257),(2346,631417429713879165496194252873),(2336,633901772310076212997872959561),(2326,42540468478800250337258183482699669642),(2303,81420123674272209094614184058619510890),(2314,68463436418682743288323410694650298396),(2306,84747736965589582246557911236860043423),(2301,691496310011280747957929830750508280791164),(2955,67707483773792744060297244),(2312,582603626102680373316287135681786393272458),(2333,526799478267997532461755115130307107635324),(2335,77380587440194849883832393),(2331,555408285517288017941214826711793234133016),(2313,40213893463953201244212910754119123082),(2357,39216992791623752836605843013016871074),(2378,2698669231637456520604512508884509076906672267),(2438,19849786623078793076898),(2429,42374274414508231187087639584320077986),(2428,76775718778589554725781662),(2374,8892235963271983939722),(2403,9408979020802237415562),(2965,9371954909571309355081),(2385,11196489335227319418683158697566365),(2426,751380855202021079236306561348010882727966),(2398,79763131981392822992620680504921030752),(2966,497700860203219017012573495308),(2967,1918084615969535038802385084382865510105169925),(2968,869283796980670480),(2392,121204148558862690169389215),(2433,1342004383172950055321442156706),(2418,42041906568333191079382965891867164796),(2368,2821373700993083896947901474339433271770087586),(2431,42373929596208670070559424247181467790),(2386,5665045422262925530063407848506778360366096546),(2424,21742089489206077926880236595146117444904797192202),(2404,42540448223629559970984041084513386620),(2370,5977447720598065201229),(2435,10993610762875463041929113221824540),(2971,10425757761823861253651710404640852),(2408,42540184430972079657582705150377820305),(2394,79763131983868702480855093898099548256),(2430,2636202143976033927656347987917983234153450116913491394606),(2437,68795783989878539878696623269993365638),(2419,1342000150641183192878173888666),(2972,579416692885094494411702804494),(2973,33400139501002715622700397620243841036),(2356,34564065903107893153550514058792337542),(2436,863439457488546129745669929684426298368254736345054833213674181305904190734958604),(2415,10993665236168192900383601551687820),(2401,344407298607797881326939659277252093362300),(2361,5810172935901659146),(2372,1332169172074363188327926972506),(2380,743216903248793553778956557081410492530827),(2421,694256123957694807841975593729188605214879),(2393,5192928281102291706053538532810890),(2376,89395410511919276267169446863836397707),(2978,8670956112923918909517),(2981,19998585559164019556458),(2379,19849786607134867472523),(2434,5172613684756014426714981155487903),(2400,42540468506025560181386264037141487669),(2988,2423047111316693071),(2989,2441233588765139106),(2371,1130514019939270794),(2358,162609857921205482301268130),(2382,8235658620829909291797123519651974),(2582,1230589779711052801927153950816),(2568,40213710912363248544497885397646409744),(2571,5132048865548969313244926354530400),(2570,626470505961001390961700651081),(2581,150218478968634375235403977),(2572,1230588872537068241440606855264),(2578,631425893522872117597226221702),(2601,40213893468910100811948924811328233611),(2592,89727048074969223904149060563351249038),(2512,22107899820246586010333432925763120508077515817094),(2614,9330864178724837619645642832101521),(2583,73611071468225548187967085478585581702),(2577,631425893522944193885579329698),(2587,1381618161534323824987022172294),(2563,84577202433451104139423500875072880802),(2566,60755016464257267872678026),(2611,5192896094359260259746163415335050),(2597,732330027665075954497355462286005153054874),(2591,10912535591707960928881791256871051),(2593,599235824432631221714265849994),(2573,5132048865548969407835912766070880),(2567,4908840828875979034844314693885982),(2515,22107899776683297368894352902784736933564347629572),(2576,40213284981763083016765562784861790218),(2554,8929129444271637897371),(2575,4908840834316551064991666789294110),(2602,181107275875854091989966000765719075655152018915704842),(2610,92718480397381605589947398501218435118),(2520,694253461222092525394289551793199823184010),(2536,329430719915803900259822306742063441461382),(2565,92718480389953965354235116851823689774),(2595,40213893506048301547788469241757384839),(2548,163818377736766120711659675),(2599,5172633485146444090183260426199178),(2562,22016321792389982379028848624842146446734546010128),(2609,40213934065916353710236875167620014156),(2579,1381613929039495504832207396998),(2603,599234313275356689682828238986),(2621,23386724915534887398406333648470320242560498491504),(2620,42540427913981346077019968542354981002),(2528,77078356183470468056236170),(2514,84411150373261897888160507199491424394),(2580,89395653918171424178699794319616000134),(2606,19849786623079463796874),(2615,732364089132544704316715913850380075753548),(2558,68626304133127167074702407714189959178),(2598,347128227605196130867453961937115174502539),(2613,10993665232843314877583437862248593),(2589,623994928077055104014215618652),(2517,2636202143976033919488573997112633952845005274670860124164),(2556,68958611132073396042905833234651766794),(2529,348491517778299462508335134345480471920774),(2557,89395491616796773656113313429115224094),(2617,8722391896358459751200628487241774),(2524,634355124398279231267327612558422402252830),(2516,526799478268037155006858196799093768315042),(2530,209827344228466296490536962436374332672245457285911375102289723516),(2527,5687324354331523954801069333377075729140891774),(2553,5352508278367569638591121547137604835792355424),(2616,191585238111964297957992100957807759030846064130457720),(2522,5620422151804514687465011213721480596857225350),(2561,2698670594926980547215661383418473112243617926),(2549,91394039726198361417854161172915527690),(2511,9736710447249597542870048956473489),(2534,582605453912869031872939503531800136917130),(2586,133895950901662865756921990),(2605,90060105641921797205720248467106054284),(2612,40213345838895414765684229941377507462),(2518,10060674399236657294680132666138762),(2535,691495811368220828490637370326481118707850),(2596,71284760213839865799385397277475561548),(2533,76473819446135219322896522),(2552,141149505751788399453437976),(2547,123622073985068243357008029),(2551,17746673119201586315409),(2604,166234864154804338035925130),(2560,141149764015213729616593034),(2550,74607830156261944592609603015381491742),(2555,2698673318016399441021214143600624977052786698),(2607,4627734056590369975626436132528368265135751178),(2559,125433728360223550345412746),(2594,66632462216217188971093080144981606476),(2600,4304373255531687295449014277264562313600516142),(2585,1089982723744088219),(2584,8929129458015734571163),(2682,599223734030601821118736244875),(2703,40213710912362946313115040984262123536),(2714,631422568939866598431345860746),(2715,77077913236405777610129542),(2653,1738485674305265807),(2720,2854824818790271277658380764243284539129020480),(2687,633898145311206883586429034630),(2690,8965456467381502418425123760783517),(2691,73443924009348314682536979125570322570),(2777,10912525692117393505918976919183406),(2785,1272675508810127782204253749253),(2750,1272675507961352336894933499983),(2701,9408970014152738693282),(2729,10993697427746669433793303524229277),(2685,631422265232559567890614927494),(2713,42374274414503999319502658380902981789),(2680,92718825317187111439741111994806222894),(2657,42374051298099070519962493227260723339),(2683,905326341184118946),(2695,905326341049901218),(2663,8985706679965552104959806201233547),(2662,564908942901092163833607897617098297401354),(2706,1617790992970375553236668705419345748120282059849904645562250933567518),(2761,4908922542591564918916221727096972),(2664,68626304165324791582304443016525480075),(2660,626470808192505835865303695517),(2752,40214035522535351797364538919932518562),(2688,75869024490446372438810811),(2697,9335183037857900486818),(2694,9408979026302547337378),(2668,654745814383784723118976344505483279777916),(2757,633900564675537694575173410822),(2735,27521768850923053226271765521253735218556890094950844556247117),(2731,631422266118115873419357667462),(2702,18853721000340604330185),(2678,66466308689505162271576061377772658826),(2666,1230589779231360893168914186448),(2652,82583198165636179445938764868681293900),(2751,4908932449436683527871327634735239),(2758,90392696626797684174777486305643479117),(2781,89395329340166414853985614735905898524),(2656,4616809664049049274426913785487247000116191252),(2716,68792457674699613213458073227759952022),(2661,10993610760759916658092255288131718),(2784,129664968791926246751699082),(2686,626470808782725077331615170717),(2711,130270686301039944436801693),(2679,42041744249624660219021575399733821579),(2699,71454118368690863851868421310156775470),(2681,344405969217443775311287294691889428774970),(2756,1483631551350441133579287821074289248001523129609883992074),(2754,40213893468910099631244705305797427339),(2674,1342000151305315529575999045708),(2676,10993665236167934722543707544199244),(2728,23295381015556358453770097577616412390260665884810),(2658,40214035473012006241669968923355914270),(2704,42540427913982856902235071955776823392),(2707,526799478268037155006599901849665188257954),(2718,49511211654003117556692437230310721705566509547532),(2670,1342000150493600234190633656483),(2671,2698696459876698571572290803171706807862411402),(2659,73148277232452664848662686),(2692,8235658619319674417551059253895302),(3033,74608114191709506433321593176889712802),(3036,72544183235002778531004488),(3038,240216612690885759959643976716363877495795501859315738),(3122,7600788228379052728458),(2111,386140243335639108769912272532638489297988947643187260),(3130,699662751974778554873462003336157789143087),(847,5999227166034909907668783858847451176763924497),(2786,155955600131338772024926225),(843,2676388908698339885029770282141274888380882961),(211,3947668863907711108322151655444667882455662645),(2107,952367327197174702178264584019094602489207852569561894948011565188565717148368943),(2236,12038034197708720340269091192761298068339754642273503346030297950642929711),(3059,281780886076530413172070195629041228570652),(1832,29232709142323098513391390132912711525301142020113),(2046,4503207488456565805106282172432430),(1431,345747988821687562900318354423239747543057),(401,86070109189977123264009810351177031728),(409,345766766195492803992308006913678527356945),(2355,23202754760108151558215922956591609582558566916113),(1888,1557195079395535372818869540316711165792928092065962082321),(1942,741484109627985380519425576108575120211714381692524568189324396724256),(3116,387645957739348382609738055890657041754705043137298492),(424,2453365120832907372570790400842865978605404232),(451,808890969790891053190642896708873619187355427418588697577021501734956),(2310,2509115622700029977421582305868998062153130028),(845,20519005770053071746614214711867607168531676828932695053608609307888910136637738515224252376714821658136956870704)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 240733915630472501 212453793799276626 163753056438523726 163332561898773846) (.w4 145743429639410206 260155792279898339 247632513568942626 80013615163838642)) (.seq (.w4 159671080883525438 163752515437921302 163332561898773846 268142542584353310) (.w4 145594578898065830 389360533086088766 43283003415926494 63261507458630878))) (.seq (.seq (.w4 207243633430824702 24563182307317514 264239631648753154 163190102262220918) (.w4 69567568630190630 357123483772454738 206010784456316642 437912724459029697)) (.seq (.w4 260578820634251734 95915813222550146 444814359091546194 210757341691972886) (.w4 221594871441076574 212449627631063082 209914892509059174 143064005703312258)))) (.seq (.seq (.seq (.w4 66511745766955159 283247327405354058 48204309962370078 142501197360334054) (.w4 101686862106767303 275074816254484890 232012512186014590 85078236541948082)) (.seq (.w4 104787222759417410 36811561493795258 134618527981309938 42161286713773150) (.w4 74945003984325778 75367736163109674 118011989721157606 210761688178560278))) (.seq (.seq (.w4 209212755592949610 209494140375471918 161499525757474710 319830342686153986) (.w4 116462597534322734 163471589986341410 299841606959599570 211125569651078)) (.seq (.w4 217517164926011386 201055663554369582 142501197570578086 105627284020697735) (.seq (.w4 209494140278213946 206112157415608354 308007646272100998 427072343080765762) (.w4 42855898839713710 145738597766336462 144612753799322882 43739163263436802)))))) (.seq (.seq (.seq (.seq (.w4 315611503668175177 119671682021658710 145597302055569730 66369900232252758) (.w4 205694056490405966 56378496138680018 208926135050896730 161499525753018262)) (.seq (.w4 116464684897606914 163471589986341410 228213901552026843 147143215548804190) (.w4 219769561824037850 319826734776128034 66362714420875310 62840751045258187))) (.seq (.seq (.w4 66510498864792918 61011167933444330 262834606294893282 43703343496495526) (.w4 106753729413976018 261283594868167150 76213763218806886 163750269024275694)) (.seq (.w4 137296606511862310 373590409551219106 163752523797172510 325181915032264018) (.seq (.w4 144610095118359750 161504400507736014 219769561809363842 62846986276803106) (.w4 27515633073192962 145606506360549534 319832773547985006 163332562071130158))))) (.seq (.seq (.seq (.w4 62846986613659498 71208454659634 142640221545247074 373590199151571102) (.w4 143771296584503242 203299646483797822 285349705376925706 147004797173307230)) (.seq (.w4 246231086446647186 75932228331307790 269168261439623090 72413782255275986) (.w4 286789850598807390 154181627281345973 210908490241613782 123923458148997210))) (.seq (.seq (.w4 74945381969889646 126596826146474058 212024898238090758 219769561809363842) (.w4 249151391221617186 56506108083643734 75941449237464394 38352054418476978)) (.seq (.w4 274090962687592294 113648182783451094 74663524712515938 93241453013830266) (.seq (.w4 209353394252875334 71464439975188362 113648182987003993 75086656355765698) (.w4 94366764492064850 212023893185596022 110413264085553694 5563965022609090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72230710616374 413428941335369714 219343810261363950 219768071517444846) (.w4 143765554305241634 413456536474813198 207524464264028469 39195843879316986)) (.seq (.w4 27515997959558810 134341883908162890 90011770733005738 210479951282907514) (.w4 141373124602047974 145743429637707570 413455943861867038 271975293084445001))) (.seq (.seq (.w4 274090963745184154 87200448484541198 74945004022992030 212023901775802526) (.w4 203581224642482722 371876993856377374 230606674697459702 219347740194178138)) (.seq (.w4 116744416018772322 126604222115940434 311248993662471702 209078155826104922) (.seq (.w4 266491418707826494 163191330553930626 154155351813591122 113652215820525166) (.w4 113225596533410158 56514139724123662 163479209341552622 145743429753313162))))) (.seq (.seq (.seq (.w4 123893935648608798 90010057086535758 211042299993329710 93241444423216615) (.w4 93702371831127446 86349280329145069 86381978035361674 14849112905428933)) (.seq (.w4 358142855252617154 430312689634444481 100139594609165402 271943069012662070) (.w4 283836729860235138 143201182616326549 299105202401646394 438854801038704758))) (.seq (.seq (.w4 397411831442648094 155731023880982189 211183037286515630 9218650224955378) (.w4 150387143935070442 213992246823553006 42155866557847226 436227731691340978)) (.seq (.w4 5559330516829378 144186753338507266 203576903740362778 145078740561891870) (.seq (.w4 207520315079597617 99295287015444886 230743533935995710 4156182022917498) (.w4 203590351345096506 306600666477958806 212030314206929470 163329637151084590)))))) (.seq (.seq (.seq (.seq (.w4 209951554349768314 436088007990777849 77626081557814666 62562647695755906) (.w4 44122918498152442 774071411607182 6263001144164354 163468046977400990)) (.seq (.w4 203442243692861242 209775413549666850 159636477370763938 143625735789413398) (.w4 163608827149229582 160660589981274670 268176445885583854 394844025316904474))) (.seq (.seq (.w4 47512077532729386 163330255619690494 101967233227497082 112075401041219394) (.w4 89864178489565798 152352671361601330 234127573022084494 217369147554211626)) (.seq (.w4 207945997938268198 243696090176358094 268187840779595902 203440452686122938) (.seq (.w4 81002802034317146 137434162540906974 202738753775931678 5559132978610874) (.w4 56224800544326934 47510788647747606 72695913208323466 209356967761875494))))) (.seq (.seq (.seq (.w4 339107173961082667 39340717316580410 143630589159481958 328555701977682390) (.w4 207519228377108530 81000869343336282 163470640853617118 146160586907390506)) (.seq (.w4 202740729461676190 113226536182585162 161505551704985382 438478998853066134) (.w4 396117654719111950 211182809787078298 163468312881995386 161474465748817738))) (.seq (.seq (.w4 345444243389219934 122103152325365558 73962547477811754 137435146051979282) (.w4 95776566291013062 209777603916141090 402687383791931390 51159887349229194)) (.seq (.w4 286621934674186474 5699874765082638 122089962275014206 202740729461674546) (.seq (.w4 141373664546887434 237778866726965242 75094043813162822 306175958615918230) (.w4 144614252735959598 68261522 0 0))))))))
def a17 : List (Nat × Nat) := [(1463,343025896080414071374854026508618609262654),(3057,5731465761698263610151472095057337591739441180),(850,41542878107970445126600694150357794874),(2242,5731465761698202777777941611470629048775073820),(341,47136104176481642005183845062607776829694542217232),(541,37388695770644792752007528038678347820),(2272,2676395711853274461552212614298305982641012780),(2937,40213710964364589614493603908604371084),(665,1059749518345627232146528206892),(613,560821898796531468144859912384507121213580),(2544,1427420576919247067484151809798016671752093713),(592,11693429366122471976830171625939198107429263106076),(711,1079557466111392487925590065204),(2016,221885373172489863965074365754759266426897),(664,8722025449481223382158391952941073),(29,734103782832594948),(2823,1272640746879475932226964799492),(507,5620136279220758094145038075258203711857631241),(1491,6066151180532914565405923351518438461138141215),(1159,6066151183025217032743839236979964065125376014),(3067,27321232675793311220121078739569404125406156207866159407824913),(435,407092514566672434174188751216422187740949310051852302),(2506,71450203727461536906400502345850691656),(522,1833487839183363376581799411799378470918842252290548429835984515088398),(2036,3126495208235371584883461262473562791200317785935691644945),(520,4472750496028326389636346346446226659456063374185987972351712003015452465933258992335955528474656)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 213221699946529 6262841906495650 207525804065754650 73295448898605550) (.w4 266491083586609749 215973966309163110 47507279788320394 5699874909655562)) (.seq (.w4 56224796249228518 402761840235970582 142217927363595377 152355475906431994) (.w4 204293162466091318 81000843566716618 154181923655191006 202738753775928646))) (.seq (.seq (.w4 402726668956898991 163609565933807242 39336787422422650 112666692624650734) (.w4 775772030566402 268176733975281842 209351972557496978 122093647483705146)) (.seq (.w4 137438534864802078 144051221169246770 128989939008970707 146018144302079250) (.w4 40614780809711598 372039647123149294 393010971961663090 136875954495368630)))) (.seq (.seq (.seq (.w4 141657283632762394 203442243632567962 131241657218701146 5699874854997826) (.w4 72088916525754 146298069059567774 163328778251607494 209210981771842058)) (.seq (.w4 40785089155372674 24149439335833909 347132015291866518 102671242650529958) (.w4 328978872082567402 430169061700601862 394839768794862038 311389877084292218))) (.seq (.seq (.w4 144613982150268730 95780238311626386 209774185076952194 48203936256824962) (.w4 775772030566402 112696993714733234 8940268700373533 70392366958354)) (.seq (.w4 389491168680411306 202738753775928646 59885709342773246 163891754058980758) (.seq (.w4 352765625017111078 158402931813195110 144045092193902954 163332068101527354) (.w4 145738374417817210 202738753775928646 59041221111742719 72703172954631338)))))) (.seq (.seq (.seq (.seq (.w4 117312583245598766 115056480989027502 96196356135520346 163896886259944094) (.w4 210477327066531858 209775413549666850 212885796917294 436079589519066738)) (.seq (.w4 50318649669265050 212308834477475238 3168043228794810 122093656134456950) (.w4 96055627295820886 268175410906209638 4439417935700330 347733362223554870))) (.seq (.seq (.w4 71432884944182117 54265938979259894 5560438653519398 216034858827818) (.w4 257348498417844226 152353328708005078 141653839002666390 122089867974481554)) (.seq (.w4 132507779210873942 113511478154168394 163896886259943502 300975302911922462) (.w4 144614239842144802 299137667165394926 145735118942836378 71435478992324011)))) (.seq (.seq (.seq (.w4 132510549555620438 113511478154168394 144614239742527566 266487540175769271) (.w4 97611449250943210 138279510907490826 127303227940871810 74804846349979022)) (.seq (.w4 95633401922390690 264800515725659978 268175410906206770 4439417935700330) (.w4 112561019181801782 69036129669810973 206817173117011874 55241146028066750))) (.seq (.seq (.w4 55520941304119430 1618655102305662 45528583967933726 347693522276527030) (.w4 47503349947895738 323488190222237786 74805439156262774 154182920229292706)) (.seq (.w4 163335040273678454 214141217489753730 347731562630289050 60032671394372937) (.seq (.w4 94089198000607286 218084670747019398 4433327564203674 1659878357803318) (.w4 263783584631565105 202736765302934210 108837137453091442 102540766059759962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64811110349344946 178248932120662570 179797645541180470 212870985371030546) (.w4 184160602172757042 186693954275054718 189368035276821710 199923407042974978)) (.seq (.w4 198938304753767738 197812452090778990 196123653768811930 128568654334858702) (.w4 89160525428755158 323488048369831754 210480797506017130 115057309915093082))) (.seq (.seq (.w4 75227737405589582 154181644624005806 197247981684461090 199501465159931386) (.w4 195279748712306222 192042189293819286 188101423652476214 185005100121134282)) (.seq (.w4 182331006235645050 180501358784222254 182893797270426610 212027234763478658) (.w4 170646775246787523 172056834566722306 173464235220996910 175153140917539670)))) (.seq (.seq (.seq (.w4 177967912160793466 178390184756450198 181486512582366178 176701472335402918) (.w4 175716361455473734 175012704077681782 174309059585053846 173323940115584190)) (.seq (.w4 172338837825590510 171494473024083234 170368624655930714 169524246969521542) (.w4 187960217993024950 217938664516949450 402305525908445166 142920734317680094))) (.seq (.seq (.w4 199079239809313586 200205182667527718 222441723008194110 274794166006128794) (.w4 207945465320642054 208929257683092906 212455236858353554 299141979127354770)) (.seq (.w4 166145683957551758 203583264608687918 127303764979159102 84655942253874574) (.seq (.w4 96055627295821586 219345816101266410 264800507135462554 163334039440134706) (.w4 182927963766199938 416371878678704233 218074621596600034 183879110170050606)))))) (.seq (.seq (.seq (.seq (.w4 115059590633036974 264800507135462554 144612092367147570 3170912121853586) (.w4 202174730117518966 4156461179410238 4441415095488034 300973305947693366)) (.seq (.w4 71285227010496154 147147231382019062 16261693471109227 96902689275588542) (.w4 94790067960483814 209353398485591190 127297185062522806 299137667040481826))) (.seq (.seq (.w4 203585961882359750 29352294128329879 209066825533165554 68717306855102274) (.w4 50878635740703790 389073242703991342 211319565730913686 100701137013646314)) (.seq (.w4 329545013133379662 144613982152761706 47503225240227886 162493325370404798) (.seq (.w4 397937345513756290 163749620394165238 145739856228322806 386407506721674319) (.w4 437061887342221298 95774753558565150 127302639889745998 26670542418025926))))) (.seq (.seq (.seq (.w4 163332244195053542 47503225240227926 182929737753236006 48204305968869313) (.w4 5559321916145686 47504513865034558 183914899960043154 50324447686110093)) (.seq (.w4 639458719630546 55950837778415622 208508943596193322 416525724618927386) (.w4 56367535596710946 202736765086926170 38355456154605202 113655393922756663))) (.seq (.seq (.w4 252556298404039474 152353203930073198 29348158174341314 213437010609770482) (.w4 49330179777436786 209078791073498306 203299715203274558 446635377871097902)) (.seq (.w4 434286891744957546 236089801859205945 209072232959647342 242534487341471554) (.seq (.w4 74945369194965682 75930613272087710 266491306993717482 29348157959373810) (.w4 83595250 0 0 0))))))))
def a18 : List (Nat × Nat) := [(2861,184310221179620950959737750863024603360109682031998992779439243281),(63,6066151178538058196206724008959680386015936529),(516,39879416019370908230710024892894674950),(2854,2676379373480460250824044331218952765298704390),(362,10993662745174659818367040415711309),(1477,4132570631999672926254),(2764,10993662763611221374926740559339564),(1240,328065435718029017805537386209188090355727),(3098,21270224100665006975447988030027333638),(2341,8722032877121459026899791637520399),(518,4861998055254845474866928434133828117465530400),(1306,272257798314999325183902506206519475044369),(3085,18270911560060718873858293114086515880197659951136),(637,1483626312963175222737995784595894138930182646986179026988)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42158696949156341 48488769875412170 212034278696617442 219767792281786262) (.w4 183887158766273602 163585777182249506 33007813809351038 209494131618153346)) (.seq (.w4 133493636590440442 300698092986502998 384570115549507054 242565496024796506) (.w4 209491722369963894 203301514797324170 105344666623350886 113929292577836826))) (.seq (.seq (.w4 96765207456714726 93246624203612814 93665211774342966 274512832647072374) (.w4 113647809034917506 323208230240358378 266068574698671462 144186744730354862)) (.seq (.w4 384572588246929642 75934358418300526 431151556890372787 159678085958275626) (.w4 161498563580595002 242567755177594022 212449709235705662 105346994548183054)))) (.seq (.seq (.seq (.w4 268178279952093158 98028413276457662 75932266659521166 377778978804535530) (.w4 72634370032834 90577126046372018 143347963168229914 268180036478640482)) (.seq (.w4 98167351009153546 203579652676456422 75932266827421334 42823756518854890) (.w4 300697174097070058 414724398080918610 232995913595826313 270992312397405558))) (.seq (.seq (.w4 144615953417439934 163471298117046818 25978720721147522 29346032067741850) (.w4 90991745009255402 100139063162112534 323491566116608218 212024103657216090)) (.seq (.w4 152350648413523982 77517358764331294 94228123014072921 209070527628511314) (.seq (.w4 75932236641015614 77517358755680490 397382887613204005 163893798125503970) (.w4 139405441003491506 90989550157631578 293656983711189526 211043678690286658)))))) (.seq (.seq (.seq (.seq (.w4 219349247864149854 427493589192220102 74804262200871266 94085886534027338) (.w4 116886321719609966 209349378444298990 203299715197769610 147004698446860834)) (.seq (.w4 152350648411426782 42821746474160414 15140810220963818 15165652118214274) (.w4 436786515314542329 163893063706677802 90990349140304330 144614239667428746))) (.seq (.seq (.w4 38920338805954198 274514658187223394 338126816469423770 161505444222535702) (.w4 162486182720373570 146021593258593054 98167351009153574 93245280043208678)) (.seq (.w4 101123667391875686 74804854942404386 87330263736715354 209070244160670126) (.w4 274512884313429822 75932236643897338 163855986459742442 263681522190462730)))) (.seq (.seq (.seq (.w4 35256186239920506 100139681754324362 163471048950094598 323489487205370558) (.w4 311243813885384794 113789482802417090 75085745767254650 384567847744506278)) (.seq (.w4 209067856158855122 144614239848437566 163332562017261202 202737001411976826) (.w4 45257763759558622 369940941419513486 160664309414306102 326442466144882766))) (.seq (.seq (.w4 105065528109370270 141375301866164062 332494947190638666 209353390004311922) (.w4 161500629616498498 47644104559503738 432564790179597670 444801620263117162)) (.seq (.w4 202737001533611462 113649578541621715 209354416508969638 312127048250627906) (.seq (.w4 264805704339231281 75093596987263486 325036435647957066 208929188849983954) (.w4 202737001533608482 134202009777189218 136026890757415066 35257796796155986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211042308670951918 212449717827344222 75932361195067010 138428520627216539) (.w4 133497691972641130 202737336475000166 436187458670370426 299150444637917110)) (.seq (.w4 266076456150829566 72845280705981678 150378493993882162 159669526221754290) (.w4 95916749482952966 113224385358924202 113649003068328018 145315126853963142))) (.seq (.seq (.w4 293656172033811110 212027415165867822 203299715197769622 142927296910661734) (.w4 152352795897434106 27515632956806786 119108062114427234 347834092028891146)) (.seq (.w4 393713125821711634 217516430698687746 268742548686051314 433120791039904254) (.w4 203581778463238982 146300967989221010 121812945551167522 163332562025650926)))) (.seq (.seq (.seq (.w4 113788550955996802 219342843857669446 27515632954578826 266066968688373783) (.w4 268182016702623750 27527396981939690 124063744918106466 161498555038894758)) (.seq (.w4 120262724386229406 212028428787720870 219766001335342998 108442721126781474) (.w4 392977923172274410 493335028898214 348115244746474758 299138178204380202))) (.seq (.seq (.w4 268184468884106586 373595743853023310 100144075387768778 135749741004130986) (.w4 74804266519694490 138427077385850314 203583260353694206 219767796631408654)) (.seq (.w4 152352680054690338 210901549620860546 432531728707950446 45283126734037354) (.seq (.w4 74806289436450413 401738083623054466 16256560986791270 163330268627803530) (.w4 202737001414205050 416139142964381002 333056565822034249 222862268925936538)))))) (.seq (.seq (.seq (.seq (.w4 38355224273949226 373594829261177834 123782441650031390 340522786314193466) (.w4 86908472233758482 95774779325745226 209071910730667922 219762427867240342)) (.seq (.w4 266066968480518098 211321988168618066 163891028032034654 444805296718944350) (.w4 63263435938770051 146156871705232570 93102107095405098 38358733310595126))) (.seq (.seq (.w4 100146124224529386 134478812936609782 212305153420102810 144614252733208378) (.w4 27515632956149762 261281515938844642 108442720954947686 211183024597569770)) (.seq (.w4 219486300143159318 160665005156900855 96478930827809098 163610222961691222) (.seq (.w4 234824268284631170 209215061865467330 77620433665464126 152351077980904706) (.w4 202737353661685130 287918181574842462 35263646849241641 155730959489765246))))) (.seq (.seq (.seq (.w4 110411942120196894 94649742731840182 220749033330510470 413424805348051378) (.w4 400899521016045166 211189299500615702 209353398594246494 143060496713586582)) (.seq (.w4 261283508743245182 108446354497280102 164739928310223082 155703082195423294) (.w4 160653150865004922 94234732832819806 74944991302855674 113368502953775666))) (.seq (.seq (.w4 325319138964606110 400898138160565594 212027415165864970 219762427867633558) (.w4 90005985414811602 164739928310223082 400934040002170942 220609271015738681)) (.seq (.w4 212307502995547010 261283508805638038 202737349418096742 134619056321927262) (.seq (.w4 24566648528080199 31878340380000258 305760953190126038 35690265564090546) (.w4 220650382192095226 0 0 0))))))))
def a19 : List (Nat × Nat) := [(2655,8843757045304311650854499959382057),(2732,560827381862014080922835577538235927339153),(107,236857796992492602699036094670407219798030),(539,626458112552690766520219312156),(2217,5131979532141282371997023274819741),(2164,189338635617748092008175278104272760344497937946517532),(2086,344404971606775677296706314254465014145052),(854,344400983922788322549087602850327408680988),(2384,190836766273686768548892321764388234934393817427836945),(321,49267896550348296643010577),(2956,2843689413962730775479668830179514886157508636),(2848,2821282494018830319651351689192754225695170588),(849,225446880968666648305331514261489534327037358608129326131794526285),(1567,18038706195357212541232209894562441146771145890732612998185933918893956026117287712341377052197962302972909199364)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 383869683754799597 124062812663389542 113647809006341042 209354416508963134) (.w4 203583260356581186 47644040191741966 219769561786811150 73677894320458238)) (.seq (.w4 164739928310223406 141379217755574334 87083977428772134 505743138291741) (.w4 43281770583625646 138850844518324546 300980306580414814 123927542707460626))) (.seq (.seq (.w4 36805136226657226 319828998473847346 209494140312422526 47644053076776854) (.w4 142922628333765390 73677894320458238 164739928310223406 211183024597569598)) (.seq (.w4 281934709350533602 425519798392521582 27663822105674946 159671076587769794) (.w4 88182265001611758 220891879677168638 123927396643178898 86907690494135826)))) (.seq (.seq (.seq (.w4 100840745032944046 88737904933145514 332494972746270802 27518579302143794) (.w4 261283508784140242 59610446037981286 210901575346358318 219486300132411874)) (.seq (.w4 89065220137226826 228347444602281925 37937543131107506 349664194997978054) (.w4 299139573776194126 69314976157991170 27796708417154042 215686778838652962))) (.seq (.seq (.w4 211121265514542 43278103062970370 146302831855469766 73677894098289994) (.w4 219486300143027190 33156874947047231 15975996332511050 264801473573489322)) (.seq (.w4 268180285700120570 144045981156049974 217830156510629890 82831216774810425) (.seq (.w4 80157870451003834 209494131740450810 90006651175639134 100842467118720095) (.w4 159671673658483186 327568263207912330 42573577840038066 210901571101727858)))))) (.seq (.seq (.seq (.seq (.w4 35684356070512502 142226633051277626 212449709235705654 145734508992335886) (.w4 219769561786814418 163750316258691582 146301646608995970 34276547367710527)) (.seq (.w4 62423722923984058 43283355474011858 70018843983415078 404691496053976058) (.w4 50454391723589646 412431907579429526 203300230423587370 27515632954185366))) (.seq (.seq (.w4 59606791090411614 299138663226607662 144613956433685898 74664443045582490) (.w4 354626540051311346 32303842990301177 209351397272916410 160654589702377486)) (.seq (.w4 257942818837043294 15978294501908473 144193427387265014 59606035048367434) (.seq (.w4 410188538799130670 379786325131730326 163752515536357858 219486300132411902) (.w4 257950206163620426 264807731328649885 38781362254717982 152353315648767046))))) (.seq (.seq (.seq (.w4 403010978646893599 70375193641838 325316003600860358 37093457536942534) (.w4 89024593908805002 203581099834934030 59606675107155982 143488056431151150)) (.seq (.w4 258330083204042735 231867299393637534 88180834797954662 88738493356903978) (.w4 77338812751087690 145740144052606866 219769561786814418 101087062246885886))) (.seq (.seq (.w4 79454693886594514 159671673537897430 31737259284041906 202737001355349998) (.w4 372182218917318639 70375187088962 257902755268723918 266486548051988462)) (.seq (.w4 444803548558197518 203440452573923478 261283594706554882 152351077928343654) (.seq (.w4 202737349238916766 163750784621907951 202737001361772590 63273751419129786) (.w4 211121317423442 42855877357010946 71117516148798 290002486121798898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150386796238537282 401460332234080710 163329564130088602 59883915137451338) (.w4 217832634750534638 300968280879345069 27520387538292706 330951141556323002)) (.seq (.w4 234832256877796118 283669604263204714 81137883026888794 75086033566109118) (.w4 96055618647165010 111115169870842534 208929150190165350 219486819879032622))) (.seq (.seq (.w4 81174235749617018 305480590765395721 113508643513114118 137432440232938414) (.w4 133633619210216442 73684194942325294 212306995936430102 146301032419366718)) (.seq (.w4 305512089952129518 145462066505387785 284222821742481170 324052261221894222) (.w4 144614248372184614 144749960756139650 343649840399980638 203308429545910085)))) (.seq (.seq (.seq (.w4 96487476866156094 249460267008985162 36810986091907870 287181294079119354) (.w4 50461792015550378 144614252735696930 268181990841980562 146298528394448914)) (.seq (.w4 202737349195924810 433687562257012830 137433101981782346 105203551095432798) (.w4 266489692031224746 403434934752325426 255232084498787970 266067926465057326))) (.seq (.seq (.w4 208366853149110210 39196569611605790 271982658810613758 305483047413810830) (.w4 64107869480223290 44122673690248470 774066935628070 5848789826994182)) (.seq (.w4 99290467691200690 154191445496639598 209351431506825710 202736765244348226) (.seq (.w4 146300942219417234 5525968299427146 27527671871242242 59041225406722327) (.w4 120686146863599678 20059818839319134 220043902754036622 441427747424508018)))))) (.seq (.seq (.seq (.seq (.w4 266068574743629838 299137701505991118 122908335196149738 154885830323670374) (.w4 393021829746856246 142637940764647914 47645848188693090 220190515913758690)) (.seq (.w4 44825025335598714 151228644108607798 154855744997896450 420457934649502310) (.w4 349246371772703022 423978669570328038 393302904960124602 48204241229121142))) (.seq (.seq (.w4 151231753464382758 4434599242043670 274521942480584794 164739795177904106) (.w4 203583260356839258 146302827709927438 383162623546197322 53134717758024710)) (.seq (.w4 208926272884648874 215264553486456466 203583350632029818 165862843277683719) (.seq (.w4 51444046744981538 62847661608079398 396527875631154622 27515633009237386) (.w4 4433327775614810 59045589235867958 164746701427377850 233668738476871742))))) (.seq (.seq (.seq (.w4 44829354794365350 393269375225628302 399342638287619430 203299715321114182) (.w4 59045941248197962 206262790710068922 399342625400631058 215123455166056186)) (.seq (.w4 142650537797004375 121670936924200258 74951047031361794 291258510741278142) (.w4 220049546494421870 267655638371080306 153196537920036221 121249008034455186))) (.seq (.seq (.w4 66223471808814518 209775928824770818 336024400954728058 399343235308916826) (.w4 3166728834451130 164739442990719286 305507356719386686 162204596291047941)) (.seq (.w4 20059586841747946 60601136308497494 66217827981657742 3171006978006650) (.seq (.w4 203583350632022142 162166621150843466 273000183900610126 153203470173409709) (.w4 262729723072679978 0 0 0))))))))
def a20 : List (Nat × Nat) := [(618,11115287886918971429919689255501852),(3023,343042013700113899107766879446257996365841),(2519,33899370837481277125889941221124841626),(549,23021327183674072777827365412716784614365442744448),(1019,343042014450632381504627563738277792456732),(632,23021159894053357050890705823860230637624408375313),(2852,53337869759106110379414196357502967820),(1547,168383259309072630228193216611677812267814605503774737),(1852,1272651628281831192302922883089),(576,348491518001472817212819417900613610233952),(3056,1327173881068488466876256747551),(3141,510065451254913163086249730059),(142,911162558709713640263600676912),(470,49269556829372524540674065),(2817,211459991632273667328444083909479908744644321432197386036893040652),(3177,4178456185143467302143597165805579),(2387,309519165923708240478932705292),(2837,61314819754337050469672252434630688780),(1901,23386847538319358780972642552834281083258601177105),(430,510080564082172057551355985937),(1939,79758243786963890857763472162052063260),(1866,13252842660303780353265918221237526396298920016033774365765857618205835275)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144621240694676917 220049275914363190 391182127479068786 117869933665785746) (.w4 164741607651483734 441818178197459006 165870823222085286 266072552069468414)) (.seq (.w4 381754214720405966 391181272670734410 406110686495703050 60599482819479114) (.w4 299137628140143866 215264562142589186 212449717783959522 141658490539546266))) (.seq (.seq (.w4 66217827981660222 92963276846958267 37234194815201018 3601632920545638) (.w4 144613982087872954 47644104616121986 372921408240419598 210476493931224241)) (.seq (.w4 115062622793305322 96196356135520346 268183365131242142 266076116689818162) (.w4 47644104558710798 161502974613981018 318741413709551710 66221985812910061)))) (.seq (.seq (.seq (.w4 60594186888876050 126147625407813250 385699726264045622 212027505283108622) (.w4 410470141875818578 268183416714109290 105068616283655066 203583170159774366)) (.seq (.w4 133633623319973818 263572318422241774 74664697527867481 212025250432097602) (.w4 202739050127757326 27515306794323671 62523757772341690 494301402574106))) (.seq (.seq (.w4 42011448131911682 163611451370177434 144191765554466686 135602792812843070) (.w4 219345824588439422 113373918946203530 339080451589214222 639896481104130)) (.seq (.w4 42855890525159426 150378992008627370 243550336248777218 211320394668908414) (.seq (.w4 113367824498238442 208927668425526058 145738069520619402 106892345184030078) (.w4 133635246717214102 3595019014709558 27516200052392378 161500685397853514)))))) (.seq (.seq (.seq (.seq (.w4 381756624120649822 253826393379210259 56367535570628094 203442226452694246) (.w4 94366837663640859 69454308131182386 202031501370399658 59045636656147262)) (.seq (.w4 142357423507312654 84375321025282150 104679900218067870 79553536929901) (.w4 144048188968082886 406206151861016218 5571459687448578 203449352051038718))) (.seq (.seq (.w4 234152105817214906 349420463887689417 31596749628582593 307445632568729594) (.w4 146160634363718874 268182394467584694 141520729517266546 84380016403880446)) (.seq (.w4 134337126080122586 36664394285779882 72832777900985310 420321638050632242) (.w4 209353398411919462 47644104616253082 219485041699914510 66226714337810050)))) (.seq (.seq (.seq (.w4 42550734204503738 78501304665102 300968981122982354 144049722066013942) (.w4 326443660328115654 123922552107768602 74804197804280626 340519354634668114)) (.seq (.w4 211186842936347050 107040384181016414 420317158623218174 318704489932466786) (.w4 144755213569298926 208926822378309306 203583260354221886 144191765384073230))) (.seq (.seq (.w4 66253012353748922 20910866848100189 59884881872749134 47645848373100650) (.w4 88994165203600142 15563727073947454 143767667428372790 89059765648164698)) (.seq (.w4 775857984046833 146302827526434010 268181982145446483 393292532712545686) (.seq (.w4 71156130166020438 62559731276907866 202738564839310990 147145508883469970) (.w4 16257201080435778 27516401638517566 239617566918804810 56405038899202022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204433595176136029 62565512701613774 398781393389291258 141658490593673810) (.w4 147141883785973822 398816878444742678 403993658408381245 164745125280030150)) (.seq (.w4 398781530884998838 47644104616253058 66229875388384014 35548450176543815) (.w4 154185432577942874 266494618465405410 3166728932895558 214141273324069174))) (.seq (.seq (.w4 72832820995763270 144191743910023254 66217828073541562 381341386771049543) (.w4 74101382173891686 338828189857554842 142640195527055550 385276869529901846)) (.seq (.w4 282538395690012718 211044563485658854 116326228028233578 125190005327073098) (.w4 75367736179756478 84657063244009198 74663524712515674 95915529718925390)))) (.seq (.seq (.seq (.w4 111116136238615198 154182920096390502 164741414384769118 300967245827997822) (.w4 212308877194762182 212027406575671098 144613982153152398 47644104558712450)) (.seq (.w4 398781694170825486 211325865458765902 100701137013646314 228349497730467918) (.w4 381332930082050034 43276818721212142 59041229702760046 20899540643550986))) (.seq (.seq (.w4 436216036288965850 144614239848437558 27515633009366658 146301646608992090) (.w4 59896052961150655 266493080811405418 335592932688333830 152361317102590702)) (.seq (.w4 16255654911745418 219485114636111830 212449709194025062 144191765384073230) (.seq (.w4 27515632956149690 146871738950291446 145594449001680138 285071361382092838) (.w4 123780908203970274 291257759081762070 145311768112343918 428206467984983626)))))) (.seq (.seq (.seq (.seq (.w4 389491611189051854 399061150384195322 274517599993005306 212449717731399658) (.w4 143764184065447578 108336265948497754 122937909190004937 391182127479066026)) (.seq (.w4 266070705186606802 274336302109366382 120132105775285902 153055731837374498) (.w4 203299715122663730 215407855136480650 27655798050494106 130123582947660262))) (.seq (.seq (.w4 113233443434467394 273104890873186394 155027018636005990 41869645497967878) (.w4 5000533800846498 29626635063864126 70413846511802 220324635068804174)) (.seq (.w4 220471978010024050 144756884518281526 203583260356712426 141658486298710030) (.seq (.w4 398781694062560586 73680569946673230 108299763132467258 289989596924904267) (.w4 266494390631204518 335591017132924358 15565019501629674 143764184065445818))))) (.seq (.seq (.seq (.w4 74247144880277338 133496910150177322 163892110235734574 219484595259905666) (.w4 29630268762691478 41768262945804350 35259493493966013 101263472675719862)) (.seq (.w4 136447286430993018 152361806705528606 146016972086254998 315757339287429430) (.w4 438903161465542646 81139867174765630 11753523790683590 492982795705586))) (.seq (.seq (.w4 5981345402781718 436216014813855922 242567510270477474 163893802536603346) (.w4 29630268762691678 74241273591831946 398783257505894490 212027415165866062)) (.seq (.w4 202736765244348310 47644104561071762 117482639320613646 35259493493966013) (.seq (.w4 101263472675719862 136447286430993018 211185240704880414 242565517350868854) (.w4 145321092734202050 63685034202568422 438901924515610958 1811))))))))
def a21 : List (Nat × Nat) := [(2649,403606235908212410543677612049),(262,38387564083738043111153681),(547,166236007979051992118223004),(1730,174243349419936743948149013873759443099659),(743,133595527286232923803738170),(2482,21270122666337997756751541038846705706),(470,6014147517122766913553),(3000,38387564083738044050808849),(3023,2810200182379560186876305350473547728554262545),(148,82513910064148547220643888),(400,155351690758986948594663486),(2833,49268413171792143209472017),(431,42372448715356393760588305503029960718),(873,42540468506039766498788461895592689692),(834,9260999673869031186449),(452,224607791533576911442471183272872818339292269698207931208898469388254821089071910474231997933497871202983380097068764435478453286234099364348436237783228420)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3179115472160529 70375187349518 5700059410014518 215545796595220638) (.w4 38213258594162678 208929506604023846 212449709235574582 144191761034974874)) (.seq (.w4 117447454840259914 219485110489256026 73682262190658122 436215847309967399) (.w4 81143346377334002 27518592241958950 74243519852384246 73681072416297522))) (.seq (.seq (.w4 146301646608994858 126136016003205178 306464520321437750 113508643513112666) (.w4 118434361105254478 15978354370485506 121386124641501626 219485114732057130)) (.seq (.w4 212027505318893670 117449898839838734 74100536102293594 274334811619794314) (.w4 145324116190889614 248335075696257902 266070426013865874 203583350632029818)))) (.seq (.seq (.seq (.w4 151226144649419667 144615347867290962 119102762309721482 391188389561436478) (.w4 74804253650652482 120690730764144062 212306162788012290 209775941822781334)) (.seq (.w4 75086970011588722 144752920108016206 248334964209257831 154886276866444674) (.w4 51732913425419622 399061150384194834 299137628140155158 215403143557361922))) (.seq (.seq (.w4 72833898887055418 144613982092462142 117447454840259914 65095561843345471) (.w4 249599681533120570 111120495670530658 154886667702177154 65658456103390474)) (.seq (.w4 343337222610426206 5571017127166406 414976877732627834 428205930886008846) (.seq (.w4 215123626871821970 291259829256261446 62839900969832482 4433327891611650) (.w4 66223201141989686 212444692544423998 146441476725382778 57210796322260790)))))) (.seq (.seq (.seq (.seq (.w4 120967180668050354 120687071483596670 74665375917739346 414968918988761966) (.w4 266074699686685722 16255667782626830 228499198685548502 49330068127549258)) (.seq (.w4 399061150384194834 3166728821223702 144756884518281526 212308877263312874) (.w4 202736765244348310 27515632951826066 144785956850173786 432699270190144965))) (.seq (.seq (.w4 277049444699942238 403986967045015294 67485681184353486 422295003963006358) (.w4 202738564798678082 47643962882332306 219482378747052814 398819322380227146)) (.seq (.w4 146028460988236985 21188536219534002 268187982412186682 141656682596994058) (.seq (.w4 74241045915174218 203585905861930054 164739928310223082 42996056595566610) (.w4 35396111849915071 22870595872687782 403858311021264898 66223196835747458))))) (.seq (.seq (.seq (.w4 299137628512917486 74239864908355226 51439575664984767 286050025650586270) (.w4 3167433343442326 219767775109127426 144753534237089162 66217643308683326)) (.seq (.w4 108450932960560111 141653035851383790 203585906230366290 164739928310223082) (.w4 22413199997341714 108446367354126926 221347603484666 205833011505470190))) (.seq (.seq (.w4 47644053085034378 219763853723763470 202737001280908358 146301036672653406) (.w4 212688975862699 24706006954094330 152356304983502062 47645844077350926)) (.seq (.w4 219486819750707982 147004771340456522 203585905861926282 137011400343588947) (.seq (.w4 127445876790201010 416094053417062486 426651964702133258 5563780229049690) (.w4 260718050456699322 127445980046230586 141658490593679002 117447454840259914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164736934733613118 266068445972336658 4153608240081990 202738564789645622) (.w4 164739928190554042 113332447858331666 401738079144839242 60736410484940134)) (.seq (.w4 117449658147996934 202736765252217926 74239864817913786 146301036672653406) (.w4 68756798217945871 163895138181383870 16267074864360278 35678772285867338))) (.seq (.seq (.w4 219486300016153134 66221453024498250 443253885923002015 59610446350455070) (.w4 27519176201152870 74243442634725470 202736816656027638 205126990726926266)) (.seq (.w4 204704774112125326 205408461463066302 425948255847126730 63967299473449358) (.w4 66651327576474818 203442243686700698 38211316994609154 268182373056939943)))) (.seq (.seq (.seq (.w4 25830081773906346 42444419585093726 435946372506134302 13159184986866886) (.w4 69174590798102534 219765988450178966 163330320007105778 202737057116397178)) (.seq (.w4 435524481057527450 12596411082408922 418918592648249626 38216436653037210) (.w4 96909587174818075 128857808920583574 146021412728669866 67068635538331322))) (.seq (.seq (.w4 212449614743015458 219766585450762254 127021795914747122 163892509751316334) (.w4 387564236081009186 9359045133937293 9935386917142630 121386313848139394)) (.seq (.w4 38212330627600238 203301514743054454 146301608005538338 202737349203533194) (.seq (.w4 2331654362005719 410039026936643586 35683166162856590 66926922051063758) (.w4 9511130300755150 144613981958647174 141373449907438582 137017361711570586)))))) (.seq (.seq (.seq (.seq (.w4 86907742204665766 436499603105978206 127019824635645378 212449717825114674) (.w4 134337439680634114 90008944644525882 212026014920413418 274514658089569662)) (.seq (.w4 68723779467284494 42399851839035086 42856517576634186 87903199653724162) (.w4 147143078023993018 203442243686699022 332669327006044162 251150504132021837))) (.seq (.seq (.w4 145311755447511466 142356079040736462 163897504764333934 219765911149290734) (.w4 143767809125715186 7533164483773430 274514658089573770 145313748377049671)) (.seq (.w4 264801825996606122 268180285815983650 236654482603967554 163470915807156114) (.seq (.w4 121531208656425022 202737336533188822 51025127598694010 127440718567770190) (.w4 163897504775478630 163752532472172474 202737336533192062 239612163854409338))))) (.seq (.seq (.seq (.w4 775411315189078 34129908258242574 403569238309274690 299145715747722862) (.w4 203583999092924778 163749156609531514 333027304889063042 75367736361553470)) (.seq (.w4 95633406182107954 127299426978957986 143201208442887622 251851026377681738) (.w4 209210766890566722 203440452691236654 163470151237046274 163329563973849150))) (.seq (.seq (.w4 393258028121265794 381469261033707506 142356079040735886 12175104925441958) (.w4 70388071728474 236652197710989234 203581164248301782 163752532451858066)) (.seq (.w4 264762631070750338 312656514511080094 116605422314652382 121390548477218670) (.seq (.w4 312691892275974690 74668640063924937 264801473522503390 116607715891681162) (.w4 219311414403993454 214931870 0 0))))))))
def a22 : List (Nat × Nat) := [(905,633902378359487083141490040991),(1039,734148866836275217),(2147,940910596906454230462401978428),(1454,940910596906454230460053168188),(489,343025896080414057772851924155378673262606),(70,121985514378873581251375269360614601536991294002528270),(2913,1817684979023122348194506722857218986578395148),(2025,343037860329132396860036491781405407813660),(624,940910596906454230459784593421),(2363,34713473954749635059301269487051928235624592711694),(53,41874738752752722305938024661422178321),(2221,5172571582401159714644418045026321),(1681,42374030983494260618139606913446600863),(1639,9736675784927980971329044071678152)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113402690953746845 143624786814636209 43005664340283862 227649134509228038) (.w4 163470915743591230 230780483583545406 160656226223853745 302244117890805578)) (.seq (.w4 494696540341454 230739286110306310 163752468084889234 36805908215338626) (.w4 100701738319679482 123923153170139226 242567510270487242 300971300135309022))) (.seq (.seq (.w4 110699576081718726 219766585450895254 74665423112965658 163893046583037078) (.w4 163330320007105778 212025439541859970 317578173393967687 37094934723629498)) (.seq (.w4 266493652038385770 110556407511714510 126454190329761762 74804266699524910) (.w4 353043771373724226 211188363394620590 212308877259773790 212168156949190446)))) (.seq (.seq (.seq (.w4 163752390720296854 114914536624822374 95638345452687082 138981974265759818) (.w4 146301607858475570 144616146807624226 143911899955173258 211739553678296258)) (.seq (.w4 144045607716335018 316874636432449694 4158230795587294 116042244814999838) (.w4 113366325422918570 163892681527201146 209494140375209778 144613982153152394))) (.seq (.seq (.w4 116607715825751702 202737336421650982 85790014526692986 265224669587901870) (.w4 36803989357529702 368528932285648890 144191950073561822 266067917705514226)) (.seq (.w4 85787880050758178 123641644177366066 93668892515045610 143905213601481762) (.seq (.w4 121109537313329154 105344885666684298 31881942856732102 155733120008786474) (.w4 127300754364892342 71676904938950 154178045231311902 144191761089894206)))))) (.seq (.seq (.seq (.seq (.w4 163474712468983738 212450641198911550 274514658089572454 124063310857570934) (.w4 101123353639194210 74805602266843226 144614239857609882 110410928377335091)) (.seq (.w4 209353398647197218 223138812694115 368530242251456602 300967907010751870) (.w4 203301514710158946 146301607881807510 212450641185542638 274514658089572454))) (.seq (.seq (.w4 124063310857570934 75227273565767762 144614239857609894 246220242687266099) (.w4 203442243686696134 143625670481383510 250725121981747642 299137628365325490)) (.seq (.w4 300967907010751870 202738564841150262 100459759779254274 213992362539810845) (.w4 203583724054843310 42190385153382018 155734081900848377 143201208323087766)))) (.seq (.seq (.seq (.w4 1477913318851758 4152952424955906 265926548827214110 75790764709712426) (.w4 76917029644602170 75227642914867878 113648998729189458 209071910730668122)) (.seq (.w4 203299715197769610 163474970210537402 161503490027753534 113970301020209366) (.w4 93530225171702281 124062404616330082 74945004002020006 106470965903952694))) (.seq (.seq (.w4 209071910730666426 143206839196782522 246681517537956170 91835177659599437) (.w4 143626882622888394 36810504728678954 266494618406034274 143201208321901314)) (.seq (.w4 116605409491097402 163576113469133350 140104214760064174 4163882942136322) (.seq (.w4 105346118412872058 100841483525490766 42293842325341218 144191761089891950) (.w4 146301608005537722 202737280671224366 130012699662686070 115056446761545713))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95774796505614426 268178992885991582 144608965469868318 39238952401572386) (.w4 36811037494812053 390628798349116446 5989029298378694 70375187098566)) (.seq (.w4 129972378353730766 147144521047540826 203295531860433478 274513455478544022) (.w4 202737349306552870 205837721785834890 208510025737251882 389926541302636854))) (.seq (.seq (.w4 83109440524460394 203301514794045430 163474970210539158 217293274812478) (.w4 44121952080823494 251826691878486018 35681443748457510 203307441804746662)) (.seq (.w4 5418867909399086 121534142036118174 163470151237054774 274514658089570366) (.w4 144607999198697354 69314520832613770 94622917385715718 430594529801865374)))) (.seq (.seq (.seq (.w4 94687534249742334 97321272454746441 77621653391213558 268179237846715938) (.w4 163330255625328442 302238238138861727 31881914129517526 203442243537535866)) (.seq (.w4 63971375510392834 113752048980920238 322788123330678378 36810805485573982) (.w4 323771494696292346 144614239787223354 152353328594752034 426090276448736898))) (.seq (.seq (.w4 302236438830579854 5561082917099194 203442243686694954 389920896260083642) (.w4 147142343304478722 161504967377225574 77625909749814934 95631598019488810)) (.seq (.w4 212024584811120714 163333974985216014 141665809044017330 163748297615016090) (.seq (.w4 202740729445814822 205837721780197018 208510025737240638 436791351726249762) (.w4 10344954907011914 83115367446151234 143068841702133750 134336821371144350)))))) (.seq (.seq (.seq (.seq (.w4 74663945638448042 150381715255270050 15973870697386218 7533808590193082) (.w4 144613982152759090 219766585393223318 146301607997672690 7573017521623586)) (.seq (.w4 3732195655229081 123932679586121806 83108864980360518 285071756354326518) (.w4 219765911146008810 113366325448216090 163470151257755002 266072599258272290))) (.seq (.seq (.w4 279407799484878862 74808424150928174 90150141740265590 31315059822891186) (.w4 285064257297387506 209075080544457174 163608483546076994 74665423136426022)) (.seq (.w4 72414439361285270 116601239020311086 202737336421650982 212025439533997690) (.seq (.w4 27092930768313423 293794409863254346 353051442327785098 208790543127878830) (.w4 37794722349127574 77902076081017386 137152782056623298 163892509704652874))))) (.seq (.seq (.seq (.w4 7533950462789642 163330320007105778 212025439533997690 141658469167477046) (.w4 161499641858131135 211458361996811974 11621367963654014 142356079376400386)) (.seq (.w4 144191761094743858 137152223675354650 163892509704652874 163330320007105778) (.w4 141665809276935802 203582963949961334 219342843857670178 411626382343608158))) (.seq (.seq (.w4 266487222383224497 22879512334114246 9931121882108398 411600243383931114) (.w4 4153059564400258 209354794405409078 141658486299498306 137151888713647154)) (.seq (.w4 163892509704652874 7533950462789642 163330320007105778 144615889176434306) (.seq (.w4 129553562331486090 37929932116136430 127019979542434262 404387185929817466) (.w4 244533480076542762 218114577824427454 0 0))))))))
def a23 : List (Nat × Nat) := [(805,1337052622093394762745700253896),(920,8722032879237964817104602265092142),(1749,436943829350593073991417506087568064782348),(299,3568489502847229992630218022282109128953438222),(278,40047557454983722616295547268028178495),(551,176907810769964079221825241129682891391950424286140399631989080110),(53,623982232105027471571237216273),(2025,348491018465793748679083600335621343903761),(1811,6490995055400639419009057407090705),(3072,5687275353670606197639376270932902238677901375),(1549,47251353944439414940626970981932783287891283818039407705655452615682686681717241230303238)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141802178726533173 436791351726244114 409768894700137278 15551602032583018) (.w4 285071966873522126 203586318422451834 37792338697459346 71715245198874)) (.seq (.w4 11751784353170626 5982655367808798 432423713345306638 113366325439434554) (.w4 163329413753933178 72414439445696526 163748297550533162 274512935807819146))) (.seq (.seq (.w4 90715323947259522 75648932099985586 75086905555091658 124632011832496362) (.w4 130956329874427338 299143980751593158 283382816544729514 395406408493767406)) (.seq (.w4 4165150168002178 11753536778875190 42995304840233334 137161878926722242) (.w4 114915700552175338 74663614912203422 163892681510816918 147284021456736810)))) (.seq (.seq (.seq (.w4 208932921207750870 212449709235050386 141658486244578970 219766585397547558) (.w4 116644570997002786 209208589366535417 430131262894315310 43558254794179930)) (.seq (.w4 211320393601615042 100701137159398378 110552194147747918 143905170651812334) (.w4 144614252733208378 202740536188147814 261852870023290490 110978272113659358))) (.seq (.seq (.w4 390901228158388786 134619606028586642 74664113142433930 100559222569896014) (.w4 212305578622126894 144614252732946234 266490804534710202 127297885143630582)) (.seq (.w4 146301607773937094 100881972301206050 130962995649253169 138700606661010630) (.seq (.w4 250724791287615958 210898203904774586 219349247780919134 144614239848437558) (.w4 143627097280155978 268179168945439926 274513455482868262 4163642361840350)))))) (.seq (.seq (.seq (.seq (.w4 43559805653030554 202737349239047494 323523859752357890 163612258920632789) (.w4 232994723858680914 74946167939729514 255899407567752362 402438867328501302)) (.seq (.w4 402475481890752450 3172926761414029 397660819520428026 55520941303857526) (.w4 205830185423275558 25826143265167154 404133910486395710 422705061348967026))) (.seq (.seq (.w4 402440297518667410 163749620400853278 391016828139804290 207519237187240026) (.w4 70375555542054 203301514651043370 270404036053894470 84656809797816398)) (.seq (.w4 95785538218823734 390901271012771914 323491540242465854 52992665961044058) (.w4 209219176744818938 141656695306000190 155726845009661926 25833513291940610)))) (.seq (.seq (.seq (.w4 404133910486395710 274513455482868262 402439344065021142 163749620400853278) (.w4 55357299937056386 52999791444295682 402440100021473842 143201182777806370)) (.seq (.w4 154178045571181374 274513455535953562 47499398524899878 163751626150577574) (.w4 74805184618796674 129552227522125126 137292487947427270 211186438993021866))) (.seq (.seq (.w4 342351342953109366 775772421951522 300967907337109682 161507669020323038) (.w4 35678076466699670 209494140314780702 144613982153152394 219766052837594770)) (.seq (.w4 16263557427565090 142498959717500230 152351541878233191 144057994458368078) (.seq (.w4 229058394969282298 410471611884056530 11753296513664206 299138585958614294) (.w4 70375187349518 5700059410017218 300967907337109662 141658486244578970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145738133962694266 73818365317284302 163751626225424486 428488366847792770) (.w4 55100227974801334 49470921580943610 430867827106056098 215545796494175158)) (.seq (.w4 414131993151349046 152355669099612774 203583152918047966 50878051727644306) (.w4 163749624698571378 219345811742203334 129551780825992346 202740729461674478))) (.seq (.seq (.w4 389462251868198794 22447636023410850 424684500434234294 210903258845872234) (.w4 129551780825990570 203299715197768174 146301607901990842 73818365317284302)) (.seq (.w4 163751626225424486 274514657943297478 299143864754934255 3742503667837802) (.w4 258468316884566774 219345798965961214 113508295541853418 96196356135913562)))) (.seq (.seq (.seq (.w4 264800975306427050 143768955882376590 6271002410553838 50878854894393446) (.w4 163751626096969030 208933178949308966 203583260356581266 141656682412445710)) (.seq (.w4 20759463703449662 50889562382871550 144613981970433350 60024652625022942) (.w4 56366075169768015 69174603683004430 393256438763425758 71839836740310))) (.seq (.seq (.w4 236792986694779530 142925127989396118 72411471461549738 20770524274295435) (.w4 219484577733476458 241728637482014602 241756311055566822 42856517663655097)) (.seq (.w4 216674840393482242 236800047742257662 144191765384600662 66640371182278750) (.seq (.w4 251998141909736011 152636418520719994 42580110484377586 5981882313546266) (.w4 70383776766966 203578887947356082 141656682413102722 147147742282321982)))))) (.seq (.seq (.seq (.seq (.w4 426084044446861322 92254731494040186 51019059732873218 319131478508504726) (.w4 141656682413102738 202732985731713730 72415908331459146 247742903851615298)) (.seq (.w4 38360704662974398 42010146756535151 310541724115348406 299140342972748366) (.w4 280995033512218470 47500455019355346 384850542514078158 144613982252503638))) (.seq (.seq (.w4 146300942164235922 164733863875775170 202740536233498718 266066968681161583) (.w4 68758052032155890 66651585274513326 127160231450576906 391187771086147642)) (.seq (.w4 117728466297228742 92114968973477962 212449717716453954 96904480413390958) (.seq (.w4 128182854669770134 251990487949060397 87898230142207934 38352999611706206) (.w4 203301489019258890 205412628597380758 394142926620956658 165167187188189234))))) (.seq (.seq (.seq (.w4 3172849360639986 128150960018105198 203295935685135042 219485140485607354) (.w4 20800151054653322 267061399389929633 60037498979164470 157278904462016618)) (.seq (.w4 74804932236479138 16256629503897810 203588521612485258 219625315386331150) (.w4 161781112419718986 439775653888464990 70440622654563553 42012238365787050))) (.seq (.seq (.w4 430035540056417186 145734165304903078 144191761089105934 49506243336013834) (.w4 217275958369701 144619862132195966 104890783994549906 209349550206033474)) (.seq (.w4 215551761058731842 395016257921679366 309420797870804497 164876718665310594) (.seq (.w4 212303504089616570 126777412476147606 394983628701762729 266066758056084910) (.w4 110414763829691774 60024652688986614 156018151067292022 2711))))))))
def a24 : List (Nat × Nat) := [(538,168653712026307664943538320),(309,97021019827450010403078175),(659,42373970074359077010786463453874200622),(1506,9298059822690453692433),(165,518611597411610886650183910443499760492556),(162,2832537671924842034591816016509171622834708492),(1717,155351690758986947520790590),(147,343031712101932724399323535675998570135569),(3124,347121414419177796853473739609182728208401),(1436,1918011104343888170544014329638763960278851595),(590,4564039870148294897478247581458490),(2806,240223737667434850883100830036919667518268650815586315),(900,2810221966765241284373836741499173594410197033),(677,256696499869994115726704441142223185139708746298576744273834372144473327063585422533202157579)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165157652436290197 144189926968602834 268180311410544702 95391303305467522) (.w4 266064696407036145 271424274587130394 3740188666825366 96900730849005906)) (.seq (.w4 141656682412969958 161781112419717182 165157652534468038 212027724228145362) (.w4 159958800881453775 266068879705184270 144189909784527290 26674115787035126))) (.seq (.seq (.w4 203307330204111223 90151790037536698 164878243500854890 42011143179669690) (.w4 83110144813509594 203301489154527682 72416135910985730 395023065132896222)) (.seq (.w4 152629808316490665 145315917315648782 124072034088591122 74804262200478994) (.w4 310540083493145146 212449717878336474 142923946879422394 157281318258542250)))) (.seq (.seq (.seq (.w4 268180221228813006 26669868048781374 20772199311542282 142960316664584286) (.w4 213255915379817 397947263794612130 145735118790799294 157281318258544606)) (.seq (.w4 203577590805759658 110413024422596622 72415624908968438 219480747007349334) (.w4 255896053183092618 68750269569631786 72415641973762998 70475849968844890))) (.seq (.seq (.w4 310540517228745153 74804253626931130 70443568997937602 430035539903055018) (.w4 212447686155240870 164737553138782222 50913996370679902 159953187206799493)) (.seq (.w4 83530948612131738 105072473117891182 430870103444491870 146016954544894402) (.seq (.w4 212449631926163346 446916552212025358 129450003066981442 42010339997592353) (.w4 42995305028190358 396105994193010850 394278103398547462 203584565892941662)))))) (.seq (.seq (.seq (.seq (.w4 141656682413102738 68505533680519178 5281523438918501 42017886435741754) (.w4 43001893330037390 71142858351247706 217439223612646 430867822747779090)) (.seq (.w4 69174603748018098 152631367462487962 3168146366476702 141656682358314582) (.w4 161781112419717182 439739322577788358 97326443770348110 201225610879901078))) (.seq (.seq (.w4 213997886204090693 141658486297271842 20772199311542282 255339129175611486) (.w4 405821029471029166 83532159804574618 391187771196379170 74804253638985130)) (.seq (.w4 209353492972636730 161781112464152386 72415624908970078 266077860546518343) (.seq (.w4 27098106179289530 3737676207563386 110421979393886926 202740536055370230) (.w4 212027724362223546 430071703527660999 15551602214247085 240345637659673310))))) (.seq (.seq (.seq (.w4 223164720421877 202733659833434114 147145410099222162 308993117910641631) (.w4 164877835356809966 143066355112421414 255795145320144266 395121797918959654)) (.seq (.w4 240313919342581774 72410630012738954 144614149653860438 164739954096541698) (.w4 203585961891010654 160899326739153630 81984348012872578 358535363827670118))) (.seq (.seq (.w4 142637932069064690 256219617714576778 212449619041130862 220190498738737154) (.w4 32866800433076342 143630413221794130 220331266281248570 288270473097056734)) (.seq (.w4 15559612241087874 160934600114897358 88878539342421806 161787236959324330) (.seq (.w4 208931791558607930 219625173597361966 25829695151871818 138981982970878319) (.w4 47499049558315054 332879841606828494 150665659919575294 90146800276406590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223152913713270742 74805756915289514 38492865004511882 220049765471950650) (.w4 138982635790210890 266067934939386442 25834458069139918 152595797686165866)) (.seq (.w4 208229435758546990 59322026385018938 270290781309048586 16263299670150530) (.w4 390617081744916570 18226254278361422 43276779816943630 144614759384286406))) (.seq (.seq (.w4 300972146243344022 165163626669217434 229091917243024470 330917075800104269) (.w4 280844344927390210 80997136948339390 133914003042535594 161787236992747846)) (.seq (.w4 209494140375209778 142503405156636770 418734150615633282 413851111105173278) (.w4 141658490419347726 21182153810186210 88176209126261339 78323141969780526)))) (.seq (.seq (.seq (.w4 75086905445911874 124204636921071694 90005289635352002 219486484868698158) (.w4 208823683014266834 409765480194310745 38075862326247866 164877680859222518)) (.seq (.w4 147284034342559114 25826521120446830 164741414313337194 141656695298135858) (.w4 268216939005808702 412865957003077317 48492437777612810 393292721594893670))) (.seq (.seq (.w4 215123459515690510 71762465195326 448183334571978550 138982725872192258) (.w4 270294719692605514 61436348267834222 212449717767572866 266068570594545678)) (.seq (.w4 142779575786603770 4446208126949726 203585905861920062 104607505260025834) (.seq (.w4 153197573031791578 99573652429376271 285357251369185654 105346118225428494) (.w4 74951085971939298 291268208777430426 203299715206027154 219486514943432342)))))) (.seq (.seq (.seq (.seq (.w4 4434672045201378 203583350632023290 70538729162002 25829695079395126) (.w4 144190021636009606 61151089782591459 145315157227538130 219486592072355810)) (.seq (.w4 419053991346378634 215407854922563710 83532339001398938 80154635039377726) (.w4 80154781130133662 307164136449446054 134477399686187470 74805430610365762))) (.seq (.seq (.w4 75087231872339150 268038315540677710 927796820640954 212449717843339946) (.w4 220047386062426126 142503177533069406 353160376159606 48202591968757090)) (.seq (.w4 44837253422714966 3166728823445142 5987556125909302 145323459058270222) (.seq (.w4 405150585276405394 91695209281163585 209071923504551950 258715424449566842) (.w4 101827573836745146 74944991099296918 91693293395315270 155167708880507086))))) (.seq (.seq (.seq (.w4 425943303574193230 143201221187806450 302235527936683258 72420782971892122) (.w4 209071923618451542 141656682413102722 220331236226308218 419053991414142858)) (.seq (.w4 58477214542266458 48484075516004282 353182198054061850 215407854922564894) (.w4 414825557300024986 48624817643130918 215123455166720938 272685692490718662))) (.seq (.seq (.w4 266068896949931886 103656456882008475 281968402030069970 161082046244651906) (.w4 928260684718046 228487464952729562 111116578664419122 272683730845506770)) (.seq (.w4 141656682418738998 74663984408500322 123921641365769662 124343866750340766) (.seq (.w4 124380558633011694 919709339553981 228487465192725046 94929383796707782) (.w4 158827300334275022 138982506863337870 127242330 0))))))))
def a25 : List (Nat × Nat) := [(1670,41873278325162401267482317203976585223),(1873,21343690836175879523565731558458245677264399100532377833127982),(2807,53337869793773568602467957286080208910),(2569,1078502368881530065280585528761944826949776786117756193088178999386153),(1143,72783833142306266922077448754858238006),(1035,145080507278724311580663965),(115,673468700663463872019080265740),(1875,5395462649296739509168580111482891),(150,103275370261594169460412602909750869397621275675951115),(1483,191585238100803033165602284427338871502543036192260208),(1905,5111570836632441347827368016183313),(436,21376937109095100297223419609770284317573025767435),(707,8965453993917873381188300433621020),(183,5111570836632441352330967643447313),(591,8080408078445621755932),(1102,37388614616251506590037061798868647976),(1566,41875124118544562006692404984879218705),(3174,343044174892420258800793670822475059691548),(883,288959952458187535324631773891066614966925552108274212588959586782300161838801437373872825136968177336324),(970,7977349038556071279131135419349199620736245426664724440438425213207748088589142191871889029154008906836195801743231220657347818988176220563163176406722707090535256551921336324)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 119143657786117581 130397386885766554 99856767807589698 124625337373363346) (.w4 381618390791425474 299704869177854462 208227477017792458 220466918718115898)) (.seq (.w4 63966135826714662 69596004409083402 2744563601976774 492591946727430) (.seq (.w4 48626281887892830 121258006000502422 209212755592941602 212449631926163254) (.w4 141658490594201614 142503177532411966 419053991257642978 299138899450462298)))) (.seq (.seq (.w4 268176072377178090 309415081302461815 66782036453301762 203440452888626838) (.w4 129271237834513802 212449717994850378 110416450935558202 156826190110069154)) (.seq (.w4 144053450215721666 143207367677772986 142215234418711966 49763774002562730) (.seq (.w4 373026579314837410 147143254182404718 209351474454277822 141656682413102914) (.w4 419047312739995710 299138899450462298 129268171370469354 105348489356445770))))) (.seq (.seq (.seq (.w4 291259829256261362 69737386179364046 392448026408583182 212027428060597622) (.w4 268181488341686166 68752073756289387 203297512036183062 397132577119475350)) (.seq (.w4 165441734457761097 102531861398917550 404268463437844962 252839268104999366) (.seq (.w4 157419925486373558 159248915641995682 147293058281967682 341646568983691326) (.w4 21892232274847430 351923221233830 59322683511342666 209494131785404470)))) (.seq (.seq (.w4 146300942219415566 419053991414140882 76634429324197978 391182127479065386) (.seq (.w4 64248327774345106 494709712956438 121257322781420998 215123734399621218) (.w4 299137666832471698 268176725212207082 270253123938097246 247488971499966554))) (.seq (.w4 223099972028266 373026673905052850 47223996685160462 299138899449294470) (.seq (.w4 494709555140586 121257322781420998 212449709235968098 69778794101676002) (.w4 152071196335217845 371767539500516742 151649306218533122 494112430043410)))))) (.seq (.seq (.seq (.seq (.w4 74955294754017010 117869186361003610 391188737683949642 266065589706886518) (.w4 215264562277196086 212449717880297442 146302827709929114 268216938996766818)) (.seq (.w4 145312824723582429 215123455076674474 442034755037595115 53136650468266293) (.seq (.w4 53168021027754026 26671586215920253 153904395747922186 49755042207569530) (.w4 53273857775699430 47225611539648526 299138899449294470 105343541379405802)))) (.seq (.seq (.w4 291259829256261362 494065486729250 212449803719224774 348400382366160778) (.seq (.w4 23718727333384490 21884746241747206 356299751884078 393011165331533590) (.w4 66781967789266686 74665182609737586 48636804648217454 208937383570637186))) (.seq (.w4 203299715206027154 268181754565564054 266065662897756130 44825025335602822) (.seq (.w4 212343898426908982 156434543800691357 123923239069487318 138985079759900234) (.w4 220049546491795262 223110828508125302 165721650401582386 220329213243363718))))) (.seq (.seq (.seq (.w4 130964489058229642 165301095766364010 153197804959633826 42436723002114950) (.w4 429038381667135586 349240530869748062 371758142447095850 68048618071070494)) (.seq (.w4 203442226512597070 219484577840566274 4446019396114406 205137175079489574) (.seq (.w4 44826331137376346 414829959798137142 212449640525671314 493339276542030) (.w4 353503765923174 203296842041328994 135892800725948386 165441287793879718)))) (.seq (.seq (.w4 157415333894357130 154604793296130466 212449631926163258 219515432958103482) (.seq (.w4 53836459438975657 146300942166988918 203583350632022142 212449640525671314) (.w4 54396523160993962 203307304260534282 42544471922251746 302245226350055422))) (.seq (.w4 123921568356960334 441990778871025930 228491665308061110 144191765393124010) (.seq (.w4 209775941779525562 69594823530977394 63966668074058954 215121694139678722) (.w4 47217523985553502 21463109208055238 44826674802263666 191076038)))))))
def a26 : List (Nat × Nat) := [(2991,19083934194226031022402228849971108538705349564353664430604334),(2198,688804955647072883090700934718862754529326),(2821,284372779507038073149139376407874539848438573030670350),(1131,582629214106754411472304141046765582663724),(1905,623971049393608562416646848529),(378,159582820424632068865253387),(3140,3306424001600355466085941406580753),(1508,5111570826355354400497754828144657),(1565,190835670114017183637361714067110892580904743620411420),(358,33400159736383594250735698779505655825),(1559,111906363165422353664001838778022354151680131949389451669243265035),(1528,12806765030532129835997759939802294567910974807287137892007953),(1457,35955762559399111666330979018193607925802252194564594602283209761160021105677952122327929486166769668)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 43 then (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c44f8473d0e391c3e380c6c60d841b0434dc53f0a7414e629b052e098112341f4037706b30d641aa829e053a0a2613ac244042f08560f3c1dc83b307120e201c3036706600c0817e020003340658046805c0088006400c0014 else 0x286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f3) else (if page < 3 then 0x28e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433 else (if page < 4 then 0x296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a9474 else 0x29ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6314c52988530ca6114c1298052fca5f14bd297852e8a5c94b8296e52d8a5a94b4))) else (if page < 7 then (if page < 6 then 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9095202a3e5474a8e151b2a325460a8b15142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f8 else 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab495682ace5598ab295642ac65588ab0955f2abc5574aad15582aae5558aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a8054fca9f153d) else (if page < 8 then 0x2b90571cae315c52b88570cae095bf2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b28564cac915912b20563cac7158d2b18562cac515892b10561cac31585 else (if page < 9 then 0x2c245844b07960d2c185828b0496082c0e5818b0296042c065808b0096002bfe57f8afe15fb2bf457e4afc15f72bec57d4af995f22be257c0af795ee2bda57acaf515e92bd0579caf315e32bc45784af015df2bbc5774aee15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c9 else 0x2ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c365868b0c96182c2e5858b0a9613)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d365a68b4c96982d2e5a58b4a96942d265a48b47968e2d1a5a28b4496882d0e5a18b4196822d025a00b3f967d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b1655 else 0x2dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b40b6716cc2d945b24b6416c72d8c5b14b6216c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4e969c) else (if page < 13 then 0x2e545ca4b9397262e4a5c90b9197212e3c5c74b8e171b2e345c64b8c17152e285c4cb8917102e1e5c38b86970c2e165c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e3 else (if page < 14 then 0x2ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba0173f2e7c5cf0b9d973a2e725ce0b9b97362e6a5cccb9917302e5e5cb8b96972c else 0x2f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb91771))) else (if page < 18 then (if page < 16 then 0x2fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b2 else (if page < 17 then 0x306e60d8c1a9832306260c0c17982e305a60acc15182930506098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6054c0a181330246040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f2 else 0x30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6174c2e185b30b46164c2c185730ac6150c29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1e983c307660e8c1c9838)) else (if page < 19 then 0x317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c else (if page < 20 then 0x31fa63ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc else 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9933326464c4c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x33126620cc3998633046604cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997032dc65b4cb5196932d06598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940 else 0x33ba6770ced99da33b26760ceb99d633aa6750ce999d233a2673cce719cd33986728ce499c8338e6714ce199c233826700cdf99be337a66eccdc99b7336a66d0cd999b2336266c0cd799ae335466a4cd419a7334c6694cd199a233426680cce999b33346664ccc199633266644cc8198f331c6630cc5998a) else (if page < 24 then 0x3440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a08340e6818d029a0434066808d009a0033fe67f8cfe99fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619ea33d267a0cf399e633ca6790cf199e233c26780cef99de else (if page < 25 then 0x34c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a37346c68d0d199a32346268c0d171a2d345868acd151a293450689cd131a253448688cd111a21 else 0x354e6a98d529aa435446a84d501a9f353c6a74d4e1a9b35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7134de69b8d369a6c34d669a8d349a6834ce6998d329a64))) else (if page < 29 then (if page < 27 then 0x35d66ba8d749ae835ce6b98d729ae435c66b88d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd549aa8 else (if page < 28 then 0x36766ce8d9c9b38366e6cd8d9a9b3436666cc8d981b2e365a6cb0d959b29364e6c98d929b2436466c88d909b20363c6c74d8e1b1a36326c60d8b9b1636266c40d879b0e361a6c30d859b0a36126c20d839b0536086c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc4d769aec else 0x37106e1cdc31b8537086e0cdc11b8137006df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b6e36da6dacdb51b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dab9b5636a86d48da89b50369e6d34da61b4b36926d1cda31b4536866d08da09b40367e6cf8d9e9b3c)) else (if page < 30 then 0x379a6f30de59bca37926f20de31bc537886f0cde11bc1377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373a6e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b89 else (if page < 31 then 0x3820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937ee6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd637aa6f50de99bd237a26f40de79bce else 0x38b0715ce2b1c5538a8714ce291c5138a0713ce271c4c38967120e239c46388a7110e219c4238827100e1f9c3e387a70ece1d1c39387070dce1a9c34386670c8e189c30385e70b8e169c2b385470a4e141c263848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c11)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e471c8d3918722ce449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c59 else 0x39c0737ce6f1cdc39b67368e6c9cd839ae7358e6a9cd439a47344e681ccf399c7334e661ccb39947320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e) else (if page < 35 then 0x3a5c74b4e961d2b3a5474a4e941d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b1d153a28744ce891d113a1c7434e861d073a0c7414e819d023a0073fce7e9cfc39f673e8e7c1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce1 else (if page < 36 then 0x3af075dcebb1d753ae675c8eb89d703ade75b8eb69d6c3ad475a4eb31d643ac67588eb09d603abe7578eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9a7530ea59d4a3a927520ea39d463a8a750cea11d413a8074fce9f1d3d3a7874e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f else 0x3b7c76f0edd9dba3b7276e0edb9db53b6876cced91db13b6076bced71dad3b5676a8ed49da83b4e7698ed29da43b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a))) else (if page < 40 then (if page < 38 then 0x3c067808f009e003bfe77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b887708ee09dc0 else (if page < 39 then 0x3c987928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5478a4f141e263c4a7890f119e223c40787cf0f1e1d3c38786cf0c9e173c2c7854f0a1e133c247844f071e0d3c18782cf051e093c10781cf031e04 else 0x3d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf079d8f3a9e733ce479c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563ca8794cf291e513ca0793cf271e4d)) else (if page < 41 then 0x3dae7b58f6a9ed43da67b48f689ed03d9c7b34f661ecb3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eab3d547aa4f541ea73d4c7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e92 else (if page < 42 then 0x3e447c80f8f9f1e3e3a7c70f8d1f193e307c5cf8b1f123e227c40f879f0e3e1a7c30f851f093e107c1cf831f053e087c0cf811f013e007bfcf7e9efc3df67be8f7c9ef83dee7bd4f791ef13de07bbcf771eed3dd87ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed8 else 0x3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5b3eb27d5cfaa9f543ea67d48fa81f4f3e9c7d34fa61f493e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2b3e547ca4f941f273e4c7c94f921f23)))))) else (if page < 65 then (if page < 54 then (if page < 48 then (if page < 45 then (if page < 44 then 0x3f687eccfd91fb13f5c7eb4fd61fab3f547ea0fd39fa63f4a7e90fd19fa23f427e7cfcf1f9d3f387e6cfcd1f983f2e7e58fca9f943f267e48fc89f903f1e7e34fc59f8a3f127e20fc39f863f0a7e10fc19f823f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07db8fb69f6c else 0x3ffa7ff0ffd9ffa3ff27fe0ffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fac7f54fe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f08fe09fbf3f7c7ef4fdd9fba3f727ee0fdb9fb6) else (if page < 46 then 0x407e80f901ea03c407680e901ca038406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe else (if page < 47 then 0x4104820503fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06540c8818d031206140c0817d02f205d40b8816d02d205940b0815d02b205540a8814d029205140a0813d027204c40968129024a048408e8119022a04440868109020a040 else 0x41aa8351069a0d241a28341067a0ce41988321063a0c441868309060a0c0417a82f105da0b8416e82d905aa0b4416482c505820af415c82b505620aa415282a1053a0a54148828d05120a0413c827504e209b4132826104b209541248245048208f411c8235046208b411482250442087410c82150422083))) else (if page < 51 then (if page < 49 then 0x427284d50992130425484a50942127424a8485090211f423c846908c2117422c845508a211342228441087a10e42168429084a1084208840107fa0fd41f283dd07b20f541e883c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c2838106fa0de41ba837106da0da41b2836106ba0d6 else (if page < 50 then 0x433286610cba196432a86510c9a192432286410c7a18e431a862d0c52187430c86150c22183430486010bfa17e42f885e50bba17542e885c90b8a17042de85b50b6216a42d285a10b3a16342c285790ae215a42ac85450a7214d4298852d0a521494290851d0a321454288850d0a0a140427c84f509e213a else 0x43c287790eea1dc43b687690eca1d843ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c7438c87150e221c3438487010df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b)) else (if page < 52 then 0x4488890d120a240447e88f911e223b447488e111ba236446a88cd118a230445e88b5116222b444e889511222224440887d10ea21a4430885d10aa21244228841107a20d44188829104a20544088809100a20043fe87f90fe21fb43f487e50fb21f443e687c90f821ef43da87b10f5a1e643ca87910f1a1e2 else (if page < 53 then 0x452a8a51149a29245208a3d147228d45188a2d145228945108a19142a28445068a09140a28044fe89f513e227b44f489dd13b227544e889cd139227144e089bd137226d44d889ad135226944ce8999132226344c2898112fa25e44ba896512ba25644aa894d129225144a0893d127224c449489251242247 else 0x45ac8b55169a2d245a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296)))) else (if page < 59 then (if page < 56 then (if page < 55 then 0x463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230b46148c251842307460c8c11181a30246028c0117fa2fe45fa8bed17d22f945f08bdd17b22f545e68bc917822ef45dc8bb517622eb45d48ba5173a2e645ca8b91171a2e245c28b8116f22dd45b88b6d16d22d7 else 0x46c08d7d1af235d46b88d6d1aca35846ae8d591aaa35446a68d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f) else (if page < 57 then 0x47468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da11b3236546c88d8d1b12361 else (if page < 58 then 0x47c88f8d1f123e147c08f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b447668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8474e8e991d2a3a4 else 0x4852909d213242548489089210a420483e907920ea41c4836906920ca417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d08f9d1f323e5))) else (if page < 62 then (if page < 60 then 0x48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba916d22d245948b0915922aa45448a69149228244f489c9135226244b489491252242447488c9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a else (if page < 61 then 0x496092bd25724ad495892ad25524a94950929d25324a54948928d25124a14940927d24f249d4938926d24d24994930925d24b24954928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23ea47c48f491e523ba47648ea91d1239a47248e291c1237a46e else 0x49e093bd27724ed49d893ad27524e949d0939d27324e549c8938d27124e149c0937d26f24dd49b8936d26d24d949b0935d26b24d549a8934d26924d149a0933d26724cd4998932d26524c94990931d26324c54988930d26124c1498092fd25f24bd497892ed25d24b9497092dd25b24b5496892cd25924b1)) else (if page < 63 then 0x4a6694c9298a5304a5e94b9296a52c4a5694a9294a5274a4c949529225234a449485290251f4a3c947528e251b4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fd49f893ed27d24f949f093dd27b24f549e893cd27924f1 else (if page < 64 then 0x4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256c4ad695a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8c95152a225434a8094fd29ea53c4a7694e929ca5384a6e94d929aa534 else 0x4b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0a96112c1a5824b0296012bfa57d))))) else (if page < 76 then (if page < 70 then (if page < 67 then (if page < 66 then 0x4bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c0 else 0x4c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c44988130fa61e4c3a987130da61a4c32986130b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326044c069809300a600) else (if page < 68 then 0x4d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9c9935326264b4c94992532426474c8c99153222643 else (if page < 69 then 0x4d8c9b1536226c34d849b0536026bf4d7c9af535da6ba4d729ae135ba6b64d6a9ad1359a6b14d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a684 else 0x4e0c9c1538227034e049c0538026ff4dfc9bf537e26fb4df49be537c26f74dec9bd537a26f34de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c7))) else (if page < 73 then (if page < 71 then 0x4e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d4e589cad39527294e509c9d39327244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c293842707 else (if page < 72 then 0x4f169e293c4a7884f0a9e113c1a7824f029e013bfa77e4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a52749 else 0x4f989f2d3e527c94f909f1d3e327c54f889f0d3e127c14f809efd3df27bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c)) else (if page < 74 then 0x501aa031405a80a5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e64fca9f913f1a7e24fc29f813ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd else (if page < 75 then 0x50aaa151429a85250a2a141427284d5098a12d42528495090a11d422a8445086a109420283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad4152829504ea099412a8245046a089410a820503ea07940ea81c5036a06940ca818502ea05940aa8135024a045408280e else 0x6828c9cd5c12be66248c28d81830405254c631821a98161caa5e99152bc0607ca4b55e72ae9526ad025a35b08b5ef6ce5955e327f5d90d03d98cb3e668a6c57175cafaa52c4bc2171a2fb95c74b90160fb3235ad8b391a8eaa0d5306d1f1a03310b5426c57d95434d46a6aa23142f285b50b4a16542c2856)))) else (if page < 81 then (if page < 78 then (if page < 77 then 0x58c4bbd55f42d1d5aaea50566bae9669e4abdd83ab4355cfea7fda63b4c456b2bd7d534af6a570ccf91a0bb4c6646cbf1986caefd67d8cda57d6af8266f0add965b2bfb5808b1c5621b23551b8bee19e9ac856834cd894e22a496358a375a16348553bead354f0b3b3530cb179819b14354f8cdcd5bdb26f else 0x5ea0bcd97a52f3f5e72bd1579aaf325e54bca59852f285e22bed5785af0f5e20bc29789af0d5df4bbe577f2efc5e0abbfd8fa2aff5716b5d16bbad765aeaac61981ab175632be4958d2b005db2ba7976ab3a95db4bb6188e34c95d8ebae946caf215dacc97157e2d096a36cf1da232b295a48d0398d0abbe) else (if page < 79 then 0x60e6c1e5842341260dec23583bb08e60e4c1f984eb08a612ec29d844b0285f98bf357f2afd65fccd0097f3afd367febf757e933f96624cc457ebaf995f36be457ce2f935f44be617c82f8c5efcbe257bcaf805f14bdf57caaf8d67bccf757be2f745edecf657b3af695ecabda17b1af645e66bd0d7a3af38 else (if page < 80 then 0x6268c49998d30f361e4c431887b0f161d2c42187db0e761d4c3d1880b0ee61f0c42587e31116840c40d88530f061b4c41587bb41f6204c43588730f561c6c41d87430ef61c8d05986030af6166c341858b0bf6106c28983e307060fac20583fb08f60d4d05584430826134c24d84a308c60f6c1e1837307a else 0x6384c71d8e7b1c463b6c7958f7b1d06362c6798cc344a6354c64d8c8b1b8634cc6898c4b1bb632cc6398da31b3632ecc758d731a76314c6698c331766292c4f98a131796294c5cd8bbb18262dec5c58a2b17d62f8c5ed8bc315662f4c4cd892b1da6278c4b589db137626ac481890b31b624ec4f58963122))) else (if page < 84 then (if page < 82 then 0x65a2cb69967b2d0659acb6d909b1fb6410d1c9a38b225648ec841a353467641ac87991d32116412c7f991332346492c7e5a3134616470c929921b21f645ad18192432076452c8f590bb244640ac8dd923321d68bad171a2db223647ec859a2d32286416c905921324b641ec7e98e731e063c8c7898e6b450 else (if page < 83 then 0x6558ca6d97cb2f265becaad94a32ba658cca7d97eb2be6548ca9d94cb2a165fccb0995332c16534cb8997d32eb6586cbf1979b2d9652eca95980b30265e0cb6197b32c765d8cae597432ca655aca7597bb2ef65a8cafd96ab2986598cb4997332e465d4cbe1965b2c865c0cb5996e32fb652acb9597732d7 else 0x66a0ccf19ae3343674acca99b0b3256744ce2d9c23321665ecced9a9b37066e8ce29998b34b669ccd159c2b329665ace399abb32b6658cd319a03326667acd799a1336e66a4ce0d9d3339e6690cd1d9a233656644cd819afb354667ecb7596f32ed65cecb1197a32c06576cb15978b2bc6570caf595532e9)) else (if page < 85 then 0x69beb6759c8ae8a545ecfad564a90467e4ca3d53c2e985580cf314712b5d5718ac5595aab2a56bcd0f95712a1a630eb05da5b2e7c5510a9b5a78b05b604ac7e152f2e5c6186d2e18c0b1005330b0419d3ac1469fec411a7bb4a36942d2799a4b3286668cccd9b1b35866aacc9d9b6b339666ece1d9c4b33e else (if page < 86 then 0x5270b34169e32ce6778c0597a5ab135cc2d3e57bd296752d4ba9d5ac29fa55bed31557629db53e0be6962eabea6400acd5a13290b555cb9cd8942cd4589cb0b952aa95968fac9dd5d62f8755d0a72d82c303267b4c861a9733c652a6d429a5aab0567d2b301575329c565ec5b9570293066e2cc91565b1ea else 0x173b2ebd5db8a8ad7712ea96a12a8fd81b2d306794c56da3a352b5a26ac514be2b8854f2ba414adb018)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10437 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10437)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 22, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5526) : wantedMask i=outRhs i := by
  by_cases he0_43 : i<2752
  · by_cases he0_21 : i<1344
    · by_cases he0_10 : i<640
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
        · by_cases he5_7 : i<448
          · by_cases he5_6 : i<384
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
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
      · by_cases he10_15 : i<960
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
            · by_cases he13_14 : i<896
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
        · by_cases he15_18 : i<1152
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
          · by_cases he18_19 : i<1216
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
    · by_cases he21_32 : i<2048
      · by_cases he21_26 : i<1664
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
            · by_cases he24_25 : i<1600
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
        · by_cases he26_29 : i<1856
          · by_cases he26_27 : i<1728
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
      · by_cases he32_37 : i<2368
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
        · by_cases he37_40 : i<2560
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
  · by_cases he43_65 : i<4160
    · by_cases he43_54 : i<3456
      · by_cases he43_48 : i<3072
        · by_cases he43_45 : i<2880
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
          · by_cases he45_46 : i<2944
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
        · by_cases he48_51 : i<3264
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
      · by_cases he54_59 : i<3776
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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
        · by_cases he59_62 : i<3968
          · by_cases he59_60 : i<3840
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
            · by_cases he63_64 : i<4096
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
    · by_cases he65_76 : i<4864
      · by_cases he65_70 : i<4480
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
          · by_cases he67_68 : i<4352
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
          · by_cases he73_74 : i<4736
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
      · by_cases he76_81 : i<5184
        · by_cases he76_78 : i<4992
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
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
