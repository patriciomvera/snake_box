import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x410103040810103fc0f103b40ea03a40e703980da035c0d503500d203440cf03380cb03200c503000bd02c80b102b80a702940a402880a1028009a0254094024c092024409002280890220087018405c0168057012c04a0124047011804400f003b00b0024006c01a00640180058014 else 0x6c41af06b41ab069c1a606901a306881a10650192064418d063018b0618184060817c05ec17505b8161058015f057815d055c14c0514144050c142050414004fc13e04f413b04e813904e013704d413404c413004bc12e04b412c04a8129049c124048c11d044410d043010b0424108) else (if page < 3 then 0x97825d097025b09682590960255094024e08ec23a08e423808d423308c823008b02290838203080820108001ff07f81fd07f01fa07e41f807dc1f607d41f407cc1f207c41f007bc1ee07b41eb07a81e907a01e707941e307841e0073c1ca07241c707181c307001bf06f81bd06dc1b4 else 0xb4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40afc2be0af42ba0ae02b60ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029e0a7429a0a5c2960a502930a1827809c427009bc26e09a826909a026509902630988260)) else (if page < 6 then (if page < 5 then 0xe603940de03700db436c0dac3690d9c3660d943630d8835f0d783520d443500d3c34e0d343410cf833d0cc03290ca03270c983250c903160c543140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f90bd82f20bc42f00bbc2eb0ba02e50b882df0b782dc0b6c2d90b5c2d4 else 0x1198462118445f117045b11684591160456114844c112c445111044310fc43e10ec43a10e0420107841b105c4160ff03fb0fe83f90fe03f70fd83f50fd03f20fc43f00fb03e30f783db0f683d90f603d70f583d50f4c3d00f3c3cb0f283c90f083c10ef03b90edc3b60e7839d0e70399) else (if page < 7 then 0x157c54d150454014fc53e14f453c14ec53a14e453814dc523148851f147851d147051b1464518145c516144c512143c50e143450c142c50a1424508141c506140c4f613b84ed13b04eb13a84e913a04e7138c4b712d44b412cc4b212bc4ae12a847e11f447c11ec47a11e447811d0472 else 0x18a862918a06271898615183460118005ff17f85fc17e85f917d05f317c85ef17b45eb17a85e917605d517485d117345c8171c5c4170c5c216ec5b616d45b416cc5b216c45ae16b05a916a059a164c591164058d162c587160857f15f457c15e457815d856a159c56515905631588561))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1adc6b61ad46b41acc6b21ac46aa1aa06a71a586951a506921a386891a146841a0c6811a0067c19dc67419c866f19a06671994664198c662198465f197865d197065b196865919606571954654194c652194464f193464b19286481914642190063c18e863318c863118c062f18b862d else 0x1d387441d0c7421cf873d1cec7381cd07321cc472b1ca87291c9c7261c947241c887211c8071f1c7871d1c7071b1c687191c607171c587151c507131c487111c3c70c1c2c70a1c247071bc86f01bbc6ee1bb46e91ba06e61b946e41b846cc1b106c01afc6be1af46bc1aec6ba1ae46b8) else (if page < 11 then 0x1fd07f31fc87f11fc07ef1fb87ed1fb07eb1fa87e61f947e41f747dc1f6c7d81f5c7d61f487d11f407cf1f387cd1f307cb1f287c91f207c71f187c51f107c31f047be1ef07bb1ee87b91e5078f1e3078b1e147841e087811dfc77e1de47701dbc76e1da07651d8475f1d747591d50750 else 0x244c90c24048ff23e88f923dc8f023b48ea23a48e4238c8e2237c8db23688d723548d4234c8d023388cd23308cb22b48ac22ac8aa22a48a822648962250893224088f217c858211883420ac82a20a4828209c8262094824208c8222084812201c8061ff47fb1fe87f91fe07f71fd87f5)) else (if page < 14 then (if page < 13 then 0x27589d527509d226e49b726d89b526c09ac26a89a926949a0267c99e267499c266c99a26609972658994263c98e25f497c25ec97625d497125b896c25a896725989652590963258895e256c95a25609562550950253492f24b892d24b092b24a891d247091b246891924609172458915 else 0x2970a5b2968a592944a492918a45290ca422904a4028fca3d28f0a3b28e8a3928e0a3728d8a3528d0a3328c4a3028bca2e28aca2a28a4a28289ca14283ca0e2834a0c2828a09281ca062808a0027fc9fe27e49f527cc9ed27ac9e927909e327889e127809df27789dd27709db27649d7) else (if page < 15 then 0x3668d7c35d8d703584d553500d3b34c4d163434d063404cf2339ccd73320cae2ce4b372cc8b2d2c78b112c18af92bd0aea2b3cac62a3ca8e2a34a8b2a20a872a18a852a00a7f29f8a7929dca7629d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a682998a64298ca622984a60297ca5e else 0x4fd13ee42850a0425908c422908141fd07a41d5052414104b4119040409100d402d0074004ff23f94fdb3f30fba3ed0faf3e80f7b3d34f4b3d18f403cc4f263c84f1c3c40f0e3c24f043bd4eea3b30eca3ae8eb03a90e9639d0e603928e1937f4de33774dd83724dbe36e4db436a4da4)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x5265498525d4965255493524548f523548a521d4835209481520147f51f947d51ed47a51e547851bd46e51a945f517945d517145b51694595161457515944f513944d513144b5129441510143f50f942f50b942c506d41a506141550514135049411504140f50213fc4fed3f94fe13f7 else 0x560157b55e956c55ad5675589561554d54a551153e54dd53654d152d54b152b54a952954a152554915235489520547151b543d50d542d4ff53f94fd53f14fb53e14f353c94f053a94e0535d4d653514d0533d4ce53254c552f94bd52f14bb52e94b852dd4b452c949f527949c526d49a) else (if page < 19 then 0x5be56f75bd56f45bc16e45b8d6da5b356cc5b156c45b056be5af16b65ac16af5a956a25a6d6955a496905a3968c5a296885a156835a0967f598966159796585959651594164f5935630589162257f15f757c55ea57855c457055bf56f15b856dd5b456c15af56b1592563d58e563558c else 0x61a185b6145850610183f60f583860dd83660b580c5fd97f45fc17eb5fa17e65f897e15f817de5f757dc5f6d7da5f5d7d45f157c35f097c05ef57b95ee17b75ed57b35ead79f5e7579c5e4d7925e317885e117825e017755dd176f5db17665d0173b5cd172a5c7d7145c3d7005bfd6fa)) else (if page < 22 then (if page < 21 then 0x66fd9ae66ad9aa66a59a666919a36671999664998d6629987661997365c996b6589961658195e657595a656194764e593864dd93464cd93264c192e64a5926647d91063bd8e9638d8cf632d8c7630d8bc62cd8ac62a98a8629d8a5627d8996255891622d882620588061f587361c586b else 0x6ae9ab96ad9aa96aa1aa56a85a9f6a75a996a61a976a51a906a3da8c6a19a856a11a836a09a816a01a7f69f9a7a69e5a7369c9a666995a606959a536945a50692da49691da3f68eda3868dda3268bda2e68a5a27688da196861a1368299fd67f19f867dd9da675d9d3672d9ca67259c1) else (if page < 23 then 0x6df9b7d6df1b7b6de9b676d99b626d7db5e6d75b5c6d6db576d59b546d45b4f6d35b486d19b456d09b316ca9b296c85b206c7db1c6c65b186c51b126c45b0c6c21b056c05b006bfdafe6bf5afc6be1af66bcdaf16bc1aeb6b55ad46b45acf6b35acc6b2dac86b19ac56b11abf6af1abb else 0x7419d0473c1cea739dcd37331ccb7321cc57311cc172f9cbb72e1cb172a1ca67255c937221c7771b1c6b71a9c6971a1c5b7165c55714dc4d70d9c3470c9c2e70b1c28708dc1f7065c0e7031bfb6fc1bed6f65bd56f1dbc56f09bc16ef5bbb6eadba86e9dba56e8db9d6e59b8d6e31b8b))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x7a49e917a41e8a798de627981e5a793de477911e427905e3e78f5e3c78e5e3878dde3678c5e18782de087819dff77f5df577adde47781ddc7765dd37749dcf7725dc8771ddbf76f5db876cdda07679d98761dd857605d7e7591d637589d53753dd3e74e1d3774b5d2b7495d237469d0a else 0x821e086820e08181f607981d606f81b606c8192063808601a80620148021ff07f69fd87f35fc57ef1fb17eb5fa67e61f8b7e1df7d7df1f6d7dadf687d8df5a7d39f437cd5f347cb9f297c99f237c55f0d7c15f017bd9ef57bd1ef17bbdeee7bb5ee37b5ded57b4ded07b35eaf7a81e9c) else (if page < 27 then 0x855e152854214e852a14985221458512143850a141850213e84f613c84ea13984e213784d213384ca13084b6128848e1228486120847e11c846e11a8466116845610a83c20ef83b20ea836a0d483220c4830e0c282f20bb82ae0a9829a0a5828a0a0827a09d827209582520928246088 else 0x8dde3758daa35c8d663528cd63228c3a3028be62e58b8a2df8b7a2dc8b6e2da8b1a2be8af62bc8ada2b48ace2a98a622948a3a28c8a2a2888a1e2858a0a27b88ee229889e226886a20787de1e1877e1c687061be861a181860217e85ee17685ce17185ae16a859a161857e15e8572159)) else (if page < 30 then (if page < 29 then 0x91e647691be46e91b646c91ae46a91a2467919a464918e462918245d916a4599156454913a44d912a44190fe43e90f243b90ea43890d643490ce43290b242b90aa429909242290324048fce3ee8fb63eb8f8a3de8f763d88f5e3d38f363cb8f263c88f163bc8ea63a78e9a3998e4e38d else 0x93a24e7938e4e293864e0937e4de93724db936a4d993624d593524d3934a4d193424cf93364cb932a4c9931e4c593124c393064c092fe4bc92ee4ba92e64b892d24b192c24af92ba4ab92aa4a992a24a692924a3928a4a1928249e927649b926a4999256491924248f922a48791fe47b) else (if page < 31 then 0x9c3e7019b8e6c8996a64598d263098be62b984a60997c25e8979e5e5977e5d2972a5c996a6596960657695ae568958e55a955a552954654f94fa53694ca53094b252a948e521947a5179456511943250994124ff93f64fb93e64f793da4f493ce4f193c24ef93ba4ed93b24eb93aa4e9 else 0x281da04a7de9ee27b79eda7b59ed27b29ec67b09ebe7ae9eb67aa9ea67a79e9a7a59e8e7a29e867a09e6e7989e5e78e9e0277f9df677b9dda7699d8a7619d7675b9d4e74f9d327459d0e73e9cf273a9cd67349cca716)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2033 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 49, refAt (1984+i.val)<10270 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2033) : refAt i<10270 := by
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
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5216, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2033) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5216, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 159921701884600257 109708834338049210 266487909663840218 260297873924227358) (.w4 147145521715151686 156856481411174490 10771144587674858 163325960463123278)) (.seq (.w4 280846045466269522 123219517336919610 61998606797938631 206817087174675426) (.w4 127441947039830246 286196788625739338 285776195597963182 285631631132134830))) (.seq (.seq (.w4 147145315686092762 137437774624788570 16962735110951054 14425736487044230) (.w4 45530263304471074 39617806986838038 143059719193821198 212401430666254)) (.seq (.w4 41735341865238630 284224342046343170 280846045466269522 283097789439876666) (.w4 283942235719011838 285665750383792202 93523409048242809 275923978561065190)))) (.seq (.seq (.seq (.w4 130120486122360358 149115344041349190 16963598397411690 160514698258612814) (.w4 99291081997328315 285947886786121290 269305137724198681 197109142516732358)) (.seq (.w4 62561165892717482 94367374365755106 126738572969577086 143768066815757810) (.w4 283097789551550254 96198048411098038 285459030381890834 37229216887016418))) (.seq (.seq (.w4 18654028693963730 127442307645510614 237920673553391078 285771827406767538) (.w4 148838202686116306 155027070299344854 7529784453566454 41735341861962470)) (.seq (.w4 268742127538606154 137437774767132610 271698031359233654 93486013850652146) (.seq (.w4 109708477855763066 156856481431623414 110552898683183027 143626582124730142) (.w4 25688887932460846 136026749164260098 182188567916384218 130683401592184394)))))) (.seq (.seq (.seq (.seq (.w4 212310702513652770 143068373802356654 218785125106523150 4715292129166438) (.w4 7530252397905078 211121303781682 3448177989976066 154745599617864226)) (.seq (.w4 125614618729713970 147286267793838142 137437774765035126 44262358964440594) (.w4 283097789439876666 140781347752054742 182188829854204634 147004234601009618))) (.seq (.seq (.w4 252698525368029274 93527927334309754 3588812435038118 143909474378520466) (.w4 40748242536829742 41728993869365990 146723304955121722 148838202591219218)) (.seq (.w4 268742153436598230 137437774767132610 252698413673451126 139970280680132578) (.w4 2471399478595354 176704384159514710 137438727989429426 148838202591219198)))) (.seq (.seq (.seq (.w4 283942235969884098 107036982584574023 160515076223471386 283242873562006494) (.w4 143908353386025602 172759156191987994 40751369256112962 10766647659266790)) (.seq (.w4 236376812935118850 146582558876700226 13725837275238538 210338591145136086) (.w4 283805784727424630 104077260334631546 284224127352637162 249602129895297010))) (.seq (.seq (.w4 133349640080621639 130821609419768902 110836757305691482 33996785844031046) (.w4 126738658920570410 61998563802418766 280846041172739806 52847560387399598)) (.seq (.w4 493790376562990 40748242539839598 283797564163952710 142641986629600490) (.seq (.w4 117870869992120198 260724871060461402 249602129897394114 30618840293412470) (.w4 147145521606237438 285208876562747482 29630139963873958 237782100702331854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137437774639730458 7529530920472082 143905694631264738 211692509003910) (.w4 45530263304470630 39617806986838038 155309210735149070 13726365574694022)) (.seq (.w4 272258022255304578 142646083907031174 166712244936089478 164312192355344290) (.w4 160518430668949194 34129148025963826 137437774690061846 10766493152644686))) (.seq (.seq (.w4 154746140568257102 51018729002173846 493790246404118 40748242539839598) (.w4 283797564163952710 148838202591223694 283942235969884098 60869906693527103)) (.seq (.w4 212843733389282 40748242539839590 44262358983577658 283097789439876666) (.w4 284228018799579094 29033221935271854 144327207016137546 40884332709220354)))) (.seq (.seq (.seq (.w4 176704384302776362 141236183450583138 44270614038511686 146582554562986374) (.w4 137438728123387990 283097789439876666 55635167297081302 142923276695569818)) (.seq (.w4 249179715412756930 267618319256588122 66924375888303538 117869534193453390) (.w4 210336946011442106 130257031702976342 141941374392406002 63969554419752814))) (.seq (.seq (.w4 115518967377104762 271555202239235953 260861086016412790 179514542616809306) (.w4 141941374252155974 283942235834228590 63966384620637774 280846045586853546)) (.seq (.w4 83671819295956855 80294076501267938 78046133584987858 137434132499990966) (.seq (.w4 141938565368713602 220858268367265646 121108558195132426 76492884422232002) (.w4 28226226693277034 283378847701341618 249601910726395110 148838202696601986)))))) (.seq (.seq (.seq (.seq (.w4 283942235969884098 49470603958619818 195387467329506886 146582009137666798) (.w4 283097789439876666 50736348000620202 71957052336312310 66781997718898698)) (.seq (.w4 13589128409714382 87895571593104922 249601910854324186 283097789447737730) (.w4 128853835818667538 139402434398323802 133322235099680426 200483234565523582))) (.seq (.seq (.w4 61150861779996634 137438796837883526 132084085148553174 121106817452056462) (.w4 260858951220791146 233276456501708670 283378834816697390 210055088823665718)) (.seq (.w4 213155380816841938 30474032193015698 128564638386422602 280845633141674038) (.seq (.w4 141938556779174838 284223388678430574 39195826452103298 72411633588471346) (.w4 133350808241506010 127015997947971414 157278955980394102 142641312329830338))))) (.seq (.seq (.seq (.w4 284223388619579270 160519251001377635 20337612923670410 130256447479022670) (.w4 141941374392406002 132086064992034670 86205981924237198 38352153163662278)) (.seq (.w4 284223388680389686 210756723250988087 13867000034036162 213148083729663690) (.w4 283097789437251126 283942235824262978 29626437453152386 284223388619577170))) (.seq (.seq (.w4 37972508224983346 208927329146833237 61154796038195650 137438796837883526) (.w4 266912796755201914 34270620074447314 82831130841121346 24703309947404674)) (.seq (.w4 96898918356943554 147286263498215290 141941374264610422 142641312194174830) (.seq (.w4 6403695426609030 210051605497447114 154890279744505614 135988756952322038) (.w4 34133112420638114 217285582 0 0))))))))
def a0 : List (Nat × Nat) := [(2032,347130056003663802635184784504110300938379),(2030,211460041947163523684726979777713091381322412461944914045770481671),(2031,6288178388818780583989763469787158),(1913,214036369567686148408262288572455212131722204610510880),(2028,2821373699829299407350065518115958200525275194),(1831,47319617131231639537976220674922339326134612869130),(2019,7600765686736986054673),(820,511818911283524097868808309718898224668716),(1388,2821324691525056993192507012673392378055589928),(1166,3163260132242217996566600216720896961073797959600113549348),(210,1277616386015018193085656440891),(588,2821324691524651255863612625580264820933402668),(269,702384846338748820091880823438729084862508),(1657,181104717946874252067334639927985306997035970364661806)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147148803194296805 280846041148493914 137438796837886902 128431631933705806) (.w4 21604241733361419 12459419047628682 249601910850784794 142641638747344834)) (.seq (.w4 284223388680396678 139966548417092835 143626508864526130 283097789533724462) (.w4 233316245130514242 34133112519724825 160518224413918150 61152274801823706))) (.seq (.seq (.w4 130253703208832646 141941374392406002 283942235834228590 39204064316427854) (.w4 102111422642357066 29879472473180590 170222891980883542 128427452944548302)) (.seq (.w4 140214918755062062 76495835124663066 87893089262439966 139968627062147778) (.w4 38211372830235874 249602318734132938 142641638747344834 280846045349748614)))) (.seq (.seq (.seq (.w4 37937426921228046 236093121944912959 114491830216887662 87893518708971250) (.w4 72694419638749491 260861085819543078 133352646436259710 130258509061233666)) (.seq (.w4 126742747722881974 132084072263651286 139403439420415886 24562572477502899) (.w4 140245759722986594 146016181561791922 126738603084025922 39196157171925122))) (.seq (.seq (.w4 37937323852890954 267619537876911166 86203749637097802 195453973784762946) (.w4 197109142497729153 275532161518340998 127019485250257993 271558359096823578)) (.seq (.w4 64677283355232106 130253711591804810 137438796837886902 63543880119553614) (.seq (.w4 251815718461836970 78885798578718402 38636737797099058 128283262190945058) (.w4 76499357000339150 157560430842939486 132086065127690178 34134412725428110)))))) (.seq (.seq (.seq (.seq (.w4 142782333044064610 283097789527560910 284223388824834006 13587827097246183) (.w4 15274379286219982 54114124896470426 191896911892518158 87189517721472858)) (.seq (.w4 176136804447227442 130260712483000890 39195972739731114 83815588968859146) (.w4 61856018172020590 61293051006617782 37933118981607770 283942235759117130))) (.seq (.seq (.w4 283097789439876666 249602129895297010 140245729763430971 69033849077565330) (.w4 12455458972176078 38915094618246682 283097789447868802 69070854717378518)) (.seq (.w4 21610808761716601 139964469468270130 39204064316428858 61856018126276462) (.seq (.w4 156290851334064062 29626398925718590 272265336452744782 143631246325518470) (.w4 164213081791078190 60169633739772369 143060823149709002 137437774531068982))))) (.seq (.seq (.seq (.w4 283097789439876666 29662158954631126 93520896475729825 175711817353725014) (.w4 67345780965183182 210757504881068158 268739430282893106 141233662317628078)) (.seq (.w4 139401141552612170 60170174905649458 272258404278013922 260157518691111046) (.w4 283942235763183578 137438831188446854 143630224254767042 272400265974357806))) (.seq (.seq (.w4 140810573774260998 27796485145825170 38212919014267594 139965959887454822) (.w4 160519044939844882 60169633649334982 143626599095666374 15841641249447726)) (.seq (.w4 137437774753760674 37933119035608694 272265336452744782 141238709023477894) (.seq (.w4 272400265974350666 140810573774260998 128283086097158110 141234263861694450) (.w4 107038793865072474 140816144299005254 13582217872477902 38352153253577058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179933306342148870 128849716948569946 268739430427594410 96198048411098038) (.w4 143768075457070142 37933119055666990 272265336452744782 141238709023477894)) (.seq (.w4 179972334599471946 75366104015245081 179935569855581722 139965959887454822) (.w4 249601910856813998 141231265832963906 56788734178296650 148838202814435286))) (.seq (.seq (.w4 63544142339706818 179972034196344490 127017475236106893 141935863857874886) (.w4 260056367918030702 78043217254089409 146863454142795294 283097789422571610)) (.seq (.w4 22029635905359682 82827806633827670 260013169143777546 249601910720758754) (.w4 25130315480895298 37933119035606106 272265336452744782 141238709023477894)))) (.seq (.seq (.seq (.w4 179937777308074826 275497329337081055 221346824048810130 61999014768746021) (.w4 69037310823563618 139971367154028082 130258036738037906 137438796837886902)) (.seq (.w4 284223388824834006 38602748406465626 260051626162717662 105630157299845129) (.w4 64530438544361322 268742780364070438 137437774767132610 164982049445711478))) (.seq (.seq (.w4 116886845749005518 138276465822864882 86628822749482874 35117918267577778) (.w4 260013688740712330 137437774624788018 15836899629273466 280846045357737050)) (.seq (.w4 12460758968108814 56788734178298162 283097789439876666 284223388587986862) (.seq (.w4 66749791039852502 64674242717486450 22596300923176718 82829047910043530) (.w4 249601910757986266 39204064316428098 37933118973611950 272265336452744782)))))) (.seq (.seq (.seq (.seq (.w4 38218867547377798 140810573855233019 128705483307685462 141938307662941814) (.w4 94368851908042606 139371438630962914 127860667680360218 132086030691665834)) (.seq (.w4 96202274567430030 141237283157902398 130258964399850314 142639177502756834) (.w4 141938299187830662 61996862990131054 61293050996917982 280846041194762586))) (.seq (.seq (.w4 69001590821556034 139404410096517782 81987754030472522 94366614252228490) (.w4 61293068169054542 179939293541500638 37933119035606078 148838202811551730)) (.seq (.w4 284223388824834006 141238270857512026 249606575057077066 155269801306689346) (.seq (.w4 59044098682061970 60166704502349694 99575924246774114 146582554565479178) (.w4 196689351411605358 86205966017040354 272259525449290630 56796250360844422))))) (.seq (.seq (.seq (.w4 249606575057083862 38214151662407490 142638348670276602 81986000580616070) (.w4 63550261407090966 197107622263461602 109847505948183434 94508103264175842)) (.seq (.w4 272441163824828022 130817361831858137 143625108938756690 283097789533724462) (.w4 132090798050840386 165050793690865550 21182622094007969 126883437834994158))) (.seq (.seq (.w4 82828738652737846 160518430652960758 13863783049793506 146298485365343918) (.w4 249606506342060102 126738302563192770 284223388824834006 139964598280589230)) (.seq (.w4 46803870323937874 53418297235277274 281545364798374490 146300491069981662) (.seq (.w4 154885439329996870 280846045466530094 139408477541402095 136025310216913818) (.w4 249601910707389934 126738302563192770 262022050036781014 0))))))))
def a1 : List (Nat × Nat) := [(1848,5192893606388742707553373175029894),(1209,284745856367872714507261681671),(1388,5132048853457866316584426637762699),(1957,90060105555256926368258759401917218955),(269,114852565067375487614459964),(490,555393996113368099221592558472105036316720),(210,155959031495973900523151419),(705,23295470218534992459065150578223955676735987990585),(1877,15468256155858851418456916029461449495067651650446171702829116),(1572,4908939871937619321618111657025675),(1847,792320314347832161333032640543),(588,5131959717543133191653341476274206),(1249,4908840829178690118604687385174155),(1429,289610619011014766724320870837624325979975176015003695),(271,155959031495973900523151420),(1278,510089029293333748532122337345),(582,7416433386980302405778),(1935,8985605159210259951473690504470643),(1172,155959031577061786043138113),(98,155959031495981599587680321),(379,189218265988728776647673877076659860135964),(1861,18818918914031862044345483108421979395799069876240)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 29629551563185429 13867678582506558 63967870918368535 139404762271779086) (.w4 45670304991221686 142641986629603298 56796250360848262 13863808714215342)) (.seq (.w4 283097789497020378 156290868514457934 137438728119983382 13582341479963574) (.w4 138281576689766094 213714761674987834 18933553968779538 201187763732024874))) (.seq (.seq (.w4 110552520699481434 114639001591159462 72553875459214318 156296194273773282) (.w4 142786177213863770 148838464676761662 283942235824263526 39204064316427854)) (.seq (.w4 29629551548761650 137437774767132610 139964598372732534 203127376237105746) (.w4 276342127984314494 142922872989225922 121248548330607818 105625372706539534)))) (.seq (.seq (.seq (.w4 153760377001021786 280846041163565346 268739743960207018 137437774531071918) (.w4 140248800655511158 13868369977475978 165719992563205350 283942235756889522)) (.seq (.w4 283097789439876666 139971427372171906 21152833236832850 34841120468828178) (.w4 154745599471321442 125612595743363378 146300508452624214 283097789533724462))) (.seq (.seq (.w4 283942235824262978 29629551563181738 165018976685589122 285908226946013583) (.w4 154745599364767554 82827939737571634 210200151316828150 132086000701083710)) (.seq (.w4 29629551548768142 128567670732823478 165719992563205182 283942235756889522) (.seq (.w4 283097789439876666 139971427372171906 71530476137288274 133350645041137670) (.w4 129414474973383282 127298546689839742 636349029876470 12456330986069050)))))) (.seq (.seq (.seq (.seq (.w4 154886328395959830 125612595725404466 280846131357880382 284223388680392210) (.w4 50737374275109978 130256739740884438 38211201029180998 117728255494395094)) (.seq (.w4 51303871878336978 272265336452744714 22597006339936390 165018976685592178) (.w4 166598648260792238 187258858386818413 61995243822849082 61858792801505050))) (.seq (.seq (.w4 156296391883038290 230176808752846682 165719992563207442 146581987557709014) (.w4 149115915396911090 49470603730423374 141238270855284130 130256739740877642)) (.seq (.w4 130112231074369094 272265336452744422 22597006339936390 130539056429079830) (.w4 12456330759674255 105629902785318478 21185143160511762 230180416401113798)))) (.seq (.seq (.seq (.w4 141941374252158590 142641312194174830 33574564782219142 128564599834739802) (.w4 261983523928605758 213538991283703690 165019070973412782 272258404255603990)) (.seq (.w4 142646083907031174 230321797042904966 75370300296207946 132086065002778230) (.w4 188240357194663550 126734179296936598 155308210208841614 146578517176419462))) (.seq (.seq (.w4 44125680239054906 57350541588237938 45671172592305738 146864059751534550) (.w4 236372977665646138 61996906141126594 62137501728835294 137438728119980378)) (.seq (.w4 35122693351775158 69038766878956766 156290851334064062 52851121145450482) (.seq (.w4 32441728380372062 2327608155641062 219770158938787346 71612281851898) (.w4 146301079605412234 54821222452760650 51159805794910222 283942235748763330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148838202686771286 230356450163494850 12463202841206685 160514371980926231) (.w4 139965307176683590 75372958812673350 261986985912239914 128431159562017170)) (.seq (.w4 148974825692139126 52847156668206762 56928320518817406 178244739994420122) (.w4 280850331817541698 40748242509305958 146160354878357506 130113154593394750))) (.seq (.seq (.w4 56648589262652950 142638838221702574 272261153158799238 143068296372097158) (.w4 154037479747525011 130675803920729714 230321209946218398 178244739849327846)) (.seq (.w4 211177150547038 57352264023736334 130113154504394314 147004788522160190) (.w4 126742679008383062 58478039199588238 71612281851898 60873424173728138)))) (.seq (.seq (.seq (.w4 148838202683229458 283942235969884098 28366448790116755 141934936010591818) (.w4 139968330699579246 99994825273676511 138282070823994926 39337835403084426)) (.seq (.w4 56928329072313766 251569250624144990 118294113260866762 156296211511184214) (.w4 267334293153060698 139970186247735726 130257031702974530 137437774765035506))) (.seq (.seq (.w4 132086464434609722 142782547827433358 46800113409005970 12460539928059002) (.w4 126734436947136506 40748242519392470 283097931048091650 267374708732399674)) (.seq (.w4 248755398415289529 197072855512060250 62561311927245822 245412883015861986) (.seq (.w4 140247241486831309 130258857159105138 148838202677992374 284223388824047554) (.w4 268601106638082331 248757004681415558 38777878988131402 37930490426229854)))))) (.seq (.seq (.seq (.seq (.w4 127446246183735130 235246613783839346 267334756846207542 256495500753703590) (.w4 146723296347095394 249606506339176054 141938299187826498 7529784312008210)) (.seq (.w4 173460567177495010 155308210148283182 146578517176419462 143061514622672750) (.w4 230321257202257878 213711845532409263 115060784621490522 109566013791472518))) (.seq (.seq (.w4 66641084137670354 87895429885527926 280846041148491546 157278955875933110) (.w4 283946522215780490 64535423897798750 61574573298878222 262124639510633651)) (.seq (.w4 21607514526521918 169382336927178282 61715426670878246 126742679004978354) (.w4 71612281851898 260720657638293898 75368900238970690 56928320518816666)))) (.seq (.seq (.seq (.w4 136027650970688494 132089161668435374 283942235762925454 283097789439876666) (.w4 61577419900817378 114494256834218274 146300508437289434 280846041164353622)) (.seq (.w4 143908276011080630 283097931073130814 64533985078644794 260720743597022758) (.w4 154045630511024222 32440414120250898 230321257086390138 267335010448510946))) (.seq (.seq (.w4 141937951306616490 154076340601692014 69040072454902225 61715426670878246) (.w4 140248530191714974 179229618901290534 139967652227784594 154041083063896522)) (.seq (.w4 126742679004975170 155308210148152130 146578517176419462 212306706108474) (.seq (.w4 159530197450163794 142639302235983834 143064199094673286 132090291238542238) (.w4 283097789429260174 67314733714971574 159564488487668566 0))))))))
def a2 : List (Nat × Nat) := [(150,792320314347832159134009384991),(98,19037967711910876528705),(1207,5172611196785127980159918022934662),(1743,958242668357194375079958691985),(1899,76169927401408374992543775),(1836,90059963622954031063573976627895476358),(1767,4908882926695332565268750966857758),(1636,76170997533264124115009601),(1133,17820460086150240018571)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 230321544849200981 249601910839381786 141938543886274370 267374717312507758) (.w4 167974463729500725 20763257156999314 175714656350963166 46800113462743150)) (.seq (.w4 256498026237593554 136023162760925246 271557375650107350 154741098345464114) (.w4 13862644788433214 104927955995398214 284223388792854358 152210941641033582))) (.seq (.seq (.w4 283097789447344270 138246427852738166 123077603022020422 128431249793683322) (.w4 34839123299866514 113226373961027118 152210941641035166 256498026191065230)) (.seq (.w4 143909354051931930 155308540723659058 117590631980926086 283097789533722358) (.w4 159565484795170422 38356443830359977 6826977233541866 633333730312326)))) (.seq (.seq (.seq (.w4 55100399631794182 51304447381407246 236511992863330138 61155307166179230) (.w4 133355799063626982 175712779407788158 46800113462743150 136023162838912610)) (.seq (.w4 61996905975193126 206817087124342738 146301075315693398 137437774765035126) (.w4 156856481436340610 126738439877107258 132086065128476630 52847156668211086))) (.seq (.seq (.w4 155308210148283182 146578517176419462 230360242492088174 140812218731926549) (.w4 16118512061715542 492592017900646 122513656554001294 51300698020579178)) (.seq (.w4 127864262592499546 112666323050760606 130256817083061126 52850859047984054) (.seq (.w4 129557531840546574 256495500753702154 143904462108823614 7533323255090710) (.w4 71612281852206 230321360153543050 148838202591092142 142780048363425730)))))) (.seq (.seq (.seq (.seq (.w4 138245362837295062 123077319554178886 83535402440001850 61715263490428314) (.w4 96901143269547442 129974989906841466 10344813250680722 127719960057156226)) (.seq (.w4 143626581991822770 137434489085959982 63548269558959694 117449387814620842) (.w4 146304446766846418 126879237367993134 154741098345464114 13862644788433214))) (.seq (.seq (.w4 142641905035317318 195457345458347910 167974463815752221 195417973484756374) (.w4 12463095340929490 130257023112515094 126738302431730614 284223388824834006)) (.seq (.w4 52847560392114482 143908804320760642 13862644788433214 267335319718137926) (.w4 127445682521479570 66780975486273242 263257759239573386 136025310305131422)))) (.seq (.seq (.seq (.w4 147286272088413618 249606506339176054 132086000567521218 143904990235926414) (.w4 13862644788433214 267335319718137926 63973010848717202 273109422097074483)) (.seq (.w4 58480968585252826 96201102114623102 82828266315255726 61997077918976094) (.w4 280846041172739806 249602129815738202 284223388692582006 71612281851898))) (.seq (.seq (.w4 146164521120235914 166675628254760466 96201329825484326 126742399718461358) (.w4 40748242509300302 146160354878357506 230320496826977918 260718497210371962)) (.seq (.w4 156290868514457614 195420421671555058 141937732231040834 284223388809371502) (.seq (.w4 34270512812300903 280567031511191470 82828266283667338 126738259592677470) (.w4 155308210268868266 146578517176419462 210339205309993018 72558814706077302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61856018134927994 280846041209180506 38604513834897218 280599299482780518) (.w4 268741272793454037 493790503833518 23293619888915990 139972123284934522)) (.seq (.w4 52855600686894710 61997743474153874 280846041172739806 61154980871865574) (.w4 46800113511895002 12460539928059002 126734436947136506 40748242519392470))) (.seq (.seq (.w4 146160354878357506 141937951290890854 142645061754625902 281690301924089734) (.w4 139404238246318046 129974989906844678 10344813295638418 127720333707909142)) (.seq (.w4 160518430668955062 12463095417996594 65517044114853398 61856018127588134) (.w4 195420421555555606 154745260299721106 40748242536829742 70697316188750)))) (.seq (.seq (.seq (.w4 128853844398768522 130257018817548346 141941374392406002 142641312194174830) (.w4 266068990487928710 280846041148492050 196123978941958834 61996764256471950)) (.seq (.w4 71960200343389926 121815651387116330 122518273670189482 193871875324184582) (.w4 268605637693867738 129552721475214770 20764279247675106 154881711161803058))) (.seq (.seq (.w4 156293368306534166 13870912685546926 130256533465009418 283097789440135154) (.w4 141795959541272082 249606437604892558 110831860982030126 46803870323937146)) (.seq (.w4 6095038673782438 261560826252428538 3874350624342030 132088787944672770) (.seq (.w4 67629412089661422 154883648259558774 105627073513588434 210055088738863058) (.w4 210197750415297574 266772807600640230 280845633264747510 149115915263351734)))))) (.seq (.seq (.seq (.seq (.w4 139403422239101290 142638791185076158 141938299187830662 71389515217837934) (.w4 78464231474794966 101403918080608130 105625368411571922 109425345039501266)) (.seq (.w4 210197750533000238 156856481428607206 98729974543486482 83533082156305846) (.w4 267478015505139478 110834356334960158 98731117064685830 96343381520223862))) (.seq (.seq (.w4 41170453916257918 266769711060418574 59885229405311574 283097931171303890) (.w4 13867545438494239 137438796837886902 271275763234705342 219726828087218134)) (.seq (.w4 155309210865570762 493824604438638 56648572135735298 143061050686506414) (.w4 146582558876696970 280846148538142794 283942235747323410 283097789439876666)))) (.seq (.seq (.seq (.w4 160512705552482699 139965281200440186 175855857664858442 70441640692353298) (.w4 101825709754880346 109566013806023978 62559705584961546 66781989133813466)) (.seq (.w4 133351443987891994 12314897460694698 143626581871758874 156715387551686446) (.w4 141938299187826830 96343476008591214 13906500793601914 265366549471763801))) (.seq (.seq (.w4 210756272270937130 132087181615105898 249601910708699486 141938543886012226) (.w4 126883510981697390 141797376844040882 81706179085836174 124204177352758754)) (.seq (.w4 63967226615760602 148833869082069130 265398396667892074 59463016940248957) (.seq (.w4 20059362395393558 139403018558443046 190672683090514230 241161088878448473) (.w4 31315931683167938 190632890137249354 14427149497078438 177571410))))))))
def a3 : List (Nat × Nat) := [(588,1020139065009697086803964805265),(1993,792320313167213512420585898015),(2019,927827842619260993),(1899,7849926418386797941981730284216466),(1895,2576150780028531205082959493455886),(1141,2843689411968746772751650862999015472442638380),(1927,628908300743688152944654680095),(98,4178565126285366346133908970897439),(558,4178636944338692762742787877904415),(1885,22016366369378055038024253013351551415020266872944),(255,2576175539433779822494122795851790),(1354,6087998070436025843274309248132868349530280707101008462422711522036621644707194279146974375867177798146349927746224154881057746518597636)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80854320617035049 211129855183190 4151869818208258 192042678743007334) (.w4 169944307631589142 143061050663571922 146864046738706498 96342428037484630)) (.seq (.w4 139400905403206078 272258022255300542 142646083907031174 137434188469837702) (.w4 235108263281794862 109567302335665634 84098257933502170 13866999920532854))) (.seq (.seq (.w4 283097789533720182 284223685177577282 13902081271729686 120969886562064097) (.w4 114491830222261126 81706350889638830 228739421817999346 150806749337028738)) (.seq (.w4 138279442296412150 249039257050350198 70440996371632682 79592867390757430) (.w4 72974322656282874 63830826943186830 35963326843260362 132090785111412706)))) (.seq (.seq (.seq (.w4 130256902790389110 137437774765035506 157560405093585282 283097789439876666) (.w4 126883510981692946 141797273772822446 78637494791905166 176417842314677341)) (.seq (.w4 22737383049204182 111961720843731294 61715280639101262 210198643768493846) (.w4 137437774624788710 141938543886274694 96343476008591214 127868681989328762))) (.seq (.seq (.w4 61997420364140146 220608394631252290 138277062681890706 22729832496701026) (.w4 143910788551873482 493824604442942 213570871651926018 143061050686506414)) (.seq (.w4 146723304955121722 139403422239104814 44125104841887678 148838202814435286) (.seq (.w4 139936600698589122 12315224120955350 137438796837886902 284223685177577430) (.w4 265401102662438778 153619660848829269 165445187583283466 273667428640820906)))))) (.seq (.seq (.seq (.seq (.w4 139400905343439766 141941374392406002 284223685041135470 93099958462681006) (.w4 271277373593947854 80152089335503974 61433797104830398 61855996647769826)) (.seq (.w4 132087499454746970 23011294588505946 143626581977924206 157700549970173742) (.w4 283097789447868774 141233941742030806 284223685003116938 71288204431229583))) (.seq (.seq (.w4 195702562318259846 133351972214867866 61573018432898778 105627082298427102) (.w4 231448174947668314 146299271451449534 249606506339176054 148975414017068866)) (.seq (.w4 283097789447868558 130537892627025878 141797050416433850 69737459241394062) (.w4 88035136663099827 236655208546770606 31036896341331934 54395952044901190)))) (.seq (.seq (.seq (.w4 280982397649097170 35677449533202154 116748809794821870 146582563171665766) (.w4 280846041164353622 127582843321785270 51307479734879462 283097789439876666)) (.seq (.w4 132084480042533258 140216787186159550 133349670194578290 191051146896016210) (.w4 16257312476962538 139965315609854966 102530483749589294 143771305321766718))) (.seq (.seq (.w4 156295270981766642 61294339519613990 132084480236652242 147286272088674366) (.w4 249606506339176054 283097789447212866 13866952867123158 23019253164608186)) (.seq (.w4 35677449385580979 48344983225175598 143909581752701862 52848612796732226) (.seq (.w4 41728993881687174 4155743783682070 279012133194104930 23017642431291258) (.w4 146723304955121722 141233941605588782 283942235747323506 141938299187824050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 279259064582872942 17523473275356466 143911974050398670 40745115690144062) (.w4 56789326750613518 45670279247895978 44122768136409058 146441821388344946)) (.seq (.w4 148838202686640198 142641312329830338 23046186904002438 124205731927365845) (.w4 44269650836164230 139970259262181034 143911974049481166 41729908730171710))) (.seq (.seq (.w4 56789326750613518 146156845925080562 143627084506533950 272260865491410734) (.w4 126742747722879110 284223685177577430 23014936603332526 178668030324152535)) (.seq (.w4 12315881018561918 156261951779311674 210757504870057718 210792268347807538) (.w4 235103862044822901 130258960202404186 197074844147716082 62561311927244206)))) (.seq (.seq (.seq (.w4 17558889368585954 104926014671492297 109707021861849102 156856481431623414) (.w4 82125781341603795 249601910838595110 155026537722613698 164422028862361590)) (.seq (.w4 139964520958722666 109706764212834858 160516231679250662 20760392460469554) (.w4 3307436203114802 2047868519649270 132082508672343930 223706603691382630))) (.seq (.seq (.w4 141230492640284634 143626581995491398 149115563180498734 141938299187827050) (.w4 141801684747362158 285732709979594638 160519835120632426 10766647878812978)) (.seq (.w4 2040794516094978 154886328263050474 125614618729713322 84097824231460730) (.seq (.w4 280846041163435486 142641312204791354 95212830148206470 13870844107755454) (.w4 137437774767132610 21750497411174006 146723296276840506 102107939409993274)))))) (.seq (.seq (.seq (.seq (.w4 81423013085125066 124204808547538218 102107940661795031 23014850896402586) (.w4 45673285876911994 210758419680137186 137438831197490634 272265241964387254)) (.seq (.w4 142646083907031174 114637252510719878 236370499388639866 124206290425287002) (.w4 128431528865237730 268746907833010834 137437774767132610 88318135302458998))) (.seq (.seq (.w4 36248559769554602 204425473383145198 61996905965356870 210197857832863454) (.w4 128426830298812402 268746907833010834 137437774767132610 46799580767784566)) (.seq (.w4 13871372290560466 26359334472716246 58054997832959550 93522790583701410) (.seq (.w4 147286272089069850 284223685001809474 249606575057083862 226134857946435394) (.w4 157277620095618221 115020443005030782 206113232202958578 104254917446406402))))) (.seq (.seq (.seq (.w4 278873113473785773 146723300573120126 175750837130956882 12317015122054825) (.w4 145313026583105402 49470960228961898 46801453481787394 45674771876742810)) (.seq (.w4 146863540062457826 141938299187826774 141801684747362158 226068321278435214) (.w4 132090445975591486 139967308388829466 172756372955926522 278872860181599042))) (.seq (.seq (.w4 57491266141226118 45670876390819406 146582563171667938 137437774624788554) (.w4 44121625918377918 283942235972636634 283097789439876666 272404101555130834)) (.seq (.w4 81979963042500266 154745260181101690 155309090592326662 10766647677886198) (.seq (.w4 146582563171799098 283942235824263242 141795925182975510 141934180310917006) (.w4 130256739740884846 219309649269952978 36248615723015742 7743))))))))
def a4 : List (Nat × Nat) := [(597,5132048865548083833500591478513810),(1354,42374031008251247609167809910276186227),(791,148707174052606756505026764),(1898,156546007255299195889075920364195304054798),(1497,5192893606389406790340026718888070),(1670,5132046377578451779068184964972659),(124,116972982026736727330726050),(500,2843689418781871946317921747402115005952442507),(98,7600896314218407116831),(163,277694340330974369349241357349806244470801),(1589,347128061329972485036128608870481609711731),(635,18300255619487794536641),(740,621519048625736683018738163858),(1248,1272679131897800909954646392863),(2032,8892258471370623139871),(1606,5152356023372796683657678812725279),(1270,10425787472082388135405063743586335),(1935,57224256930548214371116025167505257057752581633605997610561453351751653998623)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95212830149910077 13870844107755454 137437774767132610 143910697420426870) (.w4 11334107469910318 492600543741074 58759703182245894 146582558876698226)) (.seq (.w4 160519744933007442 221032612916664339 161638906034849510 132088826539477630) (.w4 280846041280880562 268746907833010834 44125177719626678 283942235972636634))) (.seq (.seq (.w4 283097789439876666 71878428399898 36244174716343258 160511528643139602) (.w4 216807206895814938 283097789533721042 178842586501418818 130258960254308697)) (.seq (.w4 256467009126469618 3448070622216406 132082508652287314 44125074630447166) (.w4 283942235972636634 283097789439876666 125612402625158894 226138530156056882)))) (.seq (.seq (.seq (.w4 62001763553057493 82265707143433262 95213697752309130 130260746977611710) (.w4 137430580509609866 226137576803078082 180640846269579965 255653485316737478)) (.seq (.w4 219765807995227854 50456079656485206 161644162985037818 45388615380833494) (.w4 2323841494220942 492600536925318 57352281052217346 45670876390819406))) (.seq (.seq (.w4 81983858522525666 146582558876700726 280846152833110090 249606136926899730) (.w4 142779528530038594 272265336452751298 98032300098392198 13871316421514202)) (.seq (.w4 18089923412268247 140245910043820734 255653485316742342 12314897655467726) (.seq (.w4 161638510896156186 4997565987230014 40743573796881806 70383777153034) (.w4 56789326804092506 143061050677729206 146582558876700726 280846152833110090)))))) (.seq (.seq (.seq (.seq (.w4 284223685001809426 137437774516395478 286053302367620726 148838202814435286) (.w4 256458960359854018 211108387160370 12321670779306082 154886328374595450)) (.seq (.w4 125612595891344838 62138773087786722 62278230597635434 94085895123961554) (.w4 2325937593327538 146161338504254678 272265241964384318 283942235824263302))) (.seq (.seq (.w4 141795925182975510 141934180310917006 130256739740884846 269271457691930586) (.w4 3448070622216406 132086386998057466 206113275294455238 120825030077911386)) (.seq (.w4 61433814247868422 285488866402437754 143062648568485898 130817322991292882) (.w4 142646015189128154 141795925182979974 141934180310917006 130256739740884846)))) (.seq (.seq (.seq (.w4 176947665330835418 226131524952326202 117026943214357917 112910372947954910) (.w4 227928079762001518 94367941357672458 123500137596129642 82267810612743442)) (.seq (.w4 206116066893564858 61857298067689818 143626199808411362 141941958335078190) (.w4 130256739740884846 160514097034633154 283942235872757042 216560233525743550))) (.seq (.seq (.w4 65094990413766133 121812262755042822 129551763694620814 57350541588237026) (.w4 122513987325727022 63128050027136730 160517644644976362 284223685079663922)) (.seq (.w4 156292328929167650 137438728119977694 130255717498159498 143910788551875510) (.seq (.w4 56787578736808254 60594006485962822 143061050766329262 142779528545376266) (.w4 272265336452751298 269907957752336518 167834555219382105 280846041157535546))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241401964661247938 112661478448107066 133351108886990382 269867915773150458) (.w4 63122767243713154 61433814247606118 214275697294641782 156295270981765410)) (.seq (.w4 61857298067688682 249606506339176054 129553644918083394 141794447744109282) (.w4 494254133419918 281546872361125470 638775463448878 13866561921549922))) (.seq (.seq (.w4 219765425738157590 71612281851898 213573599039260238 45673779637454522) (.w4 44125680304459746 283942235972636634 283097789439876666 232293669321474351)) (.seq (.w4 132054038457949654 81424018044682894 137432659327783046 211219403037413314) (.w4 252698191240431453 210198059626729338 65520389749282674 10627572366248570)))) (.seq (.seq (.seq (.w4 143910758574657014 41729908730171710 56789326750613518 45671164002375606) (.w4 46800113490005986 286053302367622106 146301079587062154 249601910727053382)) (.seq (.w4 272261470996205378 142646083907031174 13906500793606022 200205354365421625) (.w4 93667217474653154 143626526112942370 75509637737684782 98872073589821706))) (.seq (.seq (.w4 286087872587958906 47500429224641913 56789331045580818 133350331479037878) (.w4 199640493186813918 104503862320369090 156297242287871178 143627071621240666)) (.seq (.w4 249602129876557614 141796036854222454 44121625780363150 148838202814435286) (.seq (.w4 71535544247979970 74318183468614 217369113045047258 132086404214227566) (.w4 241861872793358202 187255061648967954 142779528675135406 114632967154764270)))))) (.seq (.seq (.seq (.seq (.w4 146298661469883302 280846152833372234 142641312204791354 283097789544079238) (.w4 75509637727326018 284223684926050074 153760394127937062 44262641415590142)) (.seq (.w4 129415501577260714 72414946116441758 74663511815161554 82124578868498314) (.w4 193164696133898334 61857298111076066 280846041201575650 142641986629603466))) (.seq (.seq (.w4 283097789544079238 75509637727326018 284223684926050074 115022401532137742) (.w4 171913571540339746 21748161889242794 20904613019452014 139964525481754630)) (.seq (.w4 147425025295454126 143765837660098666 141938556893859314 136025086863417198) (.w4 127446469524259210 153619867092586762 71612281815651 54262876713849134)))) (.seq (.seq (.seq (.w4 139402082139046510 146160732976648074 141797819290816582 44121625780363150) (.w4 283097789439876666 283942235839202982 143061050828952159 203576783538161234)) (.seq (.w4 146159775092642734 283942235844845114 13866793759218930 130258964566183870) (.w4 64248877753503682 143627376485402338 132089750073974574 145874512058942987))) (.seq (.seq (.w4 164741805215645698 52433207731356666 81278388589105070 165440948439158650) (.w4 89443031135225510 61856018127588538 153619866970034522 146582554588549374)) (.seq (.w4 137437774765035506 283097789439876666 284223685177577430 26248324479159846) (.seq (.w4 237361743554215942 215684472389829626 126738603084155138 154885439312043250) (.w4 72558745988305206 75510161671131054 20025810 0))))))))
def a5 : List (Nat × Nat) := [(1540,628912229826375365985630109727),(1890,347130055171966162712095632508434485690483),(1606,4137891361402064939433487268716551),(866,42540468498611522575100778961503182974),(1650,73445019380789267811738613848338571410),(98,927827842619260959),(2032,50059274743495063276971097758512669036132462125086),(1175,8113558114944997792995172065853482),(386,4178565135051001100754428021555245),(1091,8670897550185508790350),(152,15130023273906634069142910820419103537815612438490133123111133625723764766)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61997146643694177 156856481431620654 153621280190042218 284223685176790978) (.w4 137437774516391706 219767365891624566 21466721141196214 160512456279000730)) (.seq (.w4 203725642742960098 72552458153827034 147424411175552878 206817087182147690) (.w4 146301307243927382 272261458103308362 260724862407610502 249602129897394114))) (.seq (.seq (.w4 13866793759215222 189331795505254334 146723296271472742 147888224505496810) (.w4 23437063400525785 141941374252155498 284223685041135470 21502339315994394)) (.seq (.w4 166992999298564689 125608704459211370 18758251673227254 50595593084797402) (.w4 133349180611826622 35537867355785106 50315337909207230 774071256293110)))) (.seq (.seq (.seq (.w4 4151874035974146 177265500160720994 126178702553580186 143062605506611190) (.w4 146582563171668074 260720064943034442 75509637727326018 284223684926050074)) (.seq (.w4 280846045439135274 2049358810514666 141938299187826346 262550140710002542) (.w4 148834088093157030 283942235969884098 13866793953595326 247209763301200142))) (.seq (.seq (.w4 13441995701424090 161923941524380966 272260702202171274 284223685031170182) (.w4 141934180187315442 130260162725355374 56757334744436266 59467367949469314)) (.seq (.w4 139967798018770194 148838202794908374 260724862407609874 249602129897394114) (.seq (.w4 13866793759215222 263007014887034814 228774205666430941 140810268914945882) (.w4 129972155053836638 71709703888766578 117873154847606306 129408122690931386)))))) (.seq (.seq (.seq (.seq (.w4 214835881204977634 51299529820016746 197107355885309914 120972278704834942) (.w4 61433814253243434 74663511827482330 147004784226800122 260720743534891094)) (.seq (.w4 75509637727326018 143767177734983950 283942235747458862 141938299187822650) (.w4 141797170695708526 163189389337501582 13866952847593130 139965414415601170))) (.seq (.seq (.w4 126742133533381150 263007491376615194 64952608001954917 107455355264764658) (.w4 103938666034958878 283941750566886302 137438796837887218 136025086866693046)) (.seq (.w4 130683431756431754 124627406555025326 91131743725622198 140810427716012230) (.w4 55241244476509806 777004735471350 3448195299475458 142779747654504554)))) (.seq (.seq (.seq (.w4 73959815896436322 139966440854461734 197106883309670942 109848717139582502) (.w4 62559688389626238 72693135448409834 146441666784206130 272261161748598858)) (.seq (.w4 283942235824263302 137438796837887218 136025086866693046 153623642358350218) (.w4 143767177734983210 14145132416573230 45677756746891798 214836293535859646))) (.seq (.seq (.w4 3590371468705798 262410598416711778 130257023112512098 141796887264041910) (.w4 125612101888057230 142638795476897782 272260702052097926 127727910141366406)) (.seq (.w4 21498074527237942 61716732519585249 249601910610397558 141938303375183682) (.seq (.w4 141795925182979950 51303810646253454 206116096995821222 61433805712722826) (.w4 285492349620521594 55246140941471714 211129893717174 3448177990238210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21466738339419186 146723296351945962 283942235844845114 137438796837887218) (.w4 125612896435248054 95212830291595254 284223685063936734 197073714322673434)) (.seq (.w4 61996747065859250 271554953214363498 161924525578460062 249606506339176054) (.w4 75509856801853378 284223684926050074 236374836324962574 56789365432948391))) (.seq (.seq (.w4 31597136104325958 210758754768192786 16256273128299034 147286272099946378) (.w4 148838202696470914 66922980227354582 61997743586086830 280846041172739806)) (.seq (.w4 130260502042841594 284223684926050074 249606575057080130 155303837765898847) (.w4 147849909234370146 143061050685457846 165440948578096798 94366446784810926)))) (.seq (.seq (.seq (.w4 156290868514457614 146582554596415322 148838202811551730 141941713697705942) (.w4 130260162725355374 141793442698954850 161957558255820686 40751395015299389)) (.seq (.w4 56791847896416718 45670975175070110 142782547827164594 232293454566723502) (.w4 104923540735331214 62559714159299194 61856031008032482 210336946018388962))) (.seq (.seq (.w4 143627080211175254 157278925830037294 148838202696077450 260724862407609874) (.w4 249602129897394114 98872773596745334 284223685063938514 74913759113842458)) (.seq (.w4 107032906515023594 260723788785846058 121956646622502439 140811626042826410) (.seq (.w4 241580264643953174 284360535473980962 774689934481882 3588932654661638) (.w4 16255843646898274 147286272088543294 154744701823815186 44270510828884278)))))) (.seq (.seq (.seq (.seq (.w4 132082195362942934 75508679907286566 249602129898442686 141938299187826294) (.w4 161923378862694254 111217863536480026 163610940383235690 122799473872934450)) (.seq (.w4 103797095369346226 61715263455300650 73959828680280150 107030922301605686) (.w4 156715735473131506 141941713579348110 130260162725355374 98871979100538978))) (.seq (.seq (.w4 284223685063938514 2082107816218394 128567666424879393 258612241141141474) (.w4 21749493199339522 147145508824351182 126738650445451354 125612102009425878)) (.seq (.w4 271557014869970934 61434621838038698 137438113807800102 148972935906528886) (.w4 160514122947432386 136031456313938426 55244881289642378 4156117446498886)))) (.seq (.seq (.seq (.w4 51305448211291658 84235744105535646 64953789149683322 85500444472577582) (.w4 62279454702505206 208509454600832722 143622669335598838 153622925112840330)) (.seq (.w4 132083483850248182 160514122873904678 284223684983460346 249602129646653210) (.w4 141938299187826294 2084543182610286 225817666020901517 206115946725182306))) (.seq (.seq (.w4 122515155544511970 61715280635169842 94367374438106858 232287879600999030) (.w4 44262002496309906 98874315672587946 148975414021001682 142641986629603690)) (.seq (.w4 283097789544079238 75509637727326018 284223684926050074 128142270351118606) (.seq (.w4 234540529764206118 275775724803917314 47500575256282378 16959500878808090) (.w4 57491266141093906 34440798 0 0))))))))
def a6 : List (Nat × Nat) := [(1091,927835542019530830),(1449,601652625484581393879342932996672082559114),(1929,2843674439544541372040077378490917500449021982),(1150,927827842619260973),(262,10681146348173726623074089117919349829067864690272903022286266766370859812099880805470563201131835868945757446820704410517514)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60594006384248397 199921551564408238 215686216198198642 109849348527164330) (.w4 61996772754655238 155024218234619610 94367374440730930 143766215628622454)) (.seq (.w4 209354102980414962 146301079604891202 156715688103841866 75513619075633290) (.w4 148838202591219982 278312371364237270 139408589089738634 283097789427945978))) (.seq (.seq (.w4 249598358917156798 223741616410005110 140248787678200505 138282491572720046) (.w4 250588516242103394 25404553493551626 54818778579928330 633329479254126)) (.seq (.w4 57493009897422862 60594006402729566 146019510045443502 147286263498477626) (.w4 157560430986203122 96337115271990802 142641986629600490 142778875633147782)))) (.seq (.seq (.seq (.w4 161922734765313706 141801658976898842 137437774516395918 80574632427851382) (.w4 130537244071987407 138247574742568946 250588516242101234 45389276840008202)) (.seq (.w4 47499020482577806 57491266141093906 213572241745970782 45670876248344298) (.w4 22737279972870350 146160337937043418 260724767919247422 132083483731757154))) (.seq (.seq (.w4 141797961007701374 130256739740884878 283097789439876666 139967420310949846) (.w4 136026049026396078 54824863678562698 78181425109336078 82971666629201886)) (.seq (.w4 111395283310285830 96339498869004286 139408589089735914 284223685039821306) (.seq (.w4 139967420278964618 148838202683229458 111959229904130006 109706764220304530) (.w4 141938543886274790 78219053310353262 150943342231099557 61997962506999794)))))) (.seq (.seq (.seq (.seq (.w4 223706882813529134 260720984058170338 249602129897394114 13866793759215222) (.w4 139402430248325054 90285629797798394 241016533061932470 215682397900840466)) (.seq (.w4 61434462797499754 223708527913015078 149115915273963286 141941713697705490) (.w4 130260162725355374 153615391720802402 141797961007696562 61997145530277774))) (.seq (.seq (.w4 156295296625614226 280846041235527514 136027723985132926 284223685176790978) (.w4 130256739740877194 57352203740551383 51164594763142070 142782174223994714)) (.seq (.w4 118293297183661194 210336946128886418 153623539280844630 136030889369208042) (.w4 127723258680902026 160656208834398606 141797961007700182 272264288475881358)))) (.seq (.seq (.seq (.w4 142646083907031174 74667561077546886 275501727378906642 257060855798761270) (.w4 223707140579198226 272260865491406454 142646083907031174 13866793759219590)) (.seq (.w4 139405170437459902 129554464245518842 74664512553948930 64958758521472730) (.w4 75513619046532886 223001301337546391 117870869973767814 125473769532493438))) (.seq (.seq (.w4 61996691223678326 156296211453644762 86069381723527002 148975173613588466) (.w4 260724862407610510 265644949318862946 141937908243042170 13871316421517166)) (.seq (.w4 160515080589482934 52428156011518166 84094031712029758 160515793572139082) (.seq (.w4 110414974278768854 73962169508891794 156290868514457678 275499949466521586) (.w4 75510603992341886 136030739187044286 249602129829626250 151266255068794486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44829170197270221 56794734160320330 278871335365576062 151226797114590874) (.w4 74804232259178082 141231961531025422 156295369775187678 146723300659894106)) (.seq (.w4 260720065057853426 265646040138713186 141797170754686842 137437774516395918) (.w4 141938299187826294 160519770698620782 151266023138728150 213570802932188753))) (.seq (.seq (.w4 22730704292349446 265646040138715098 141797170754686842 137437774516395918) (.w4 45677722500140662 283097789439876666 283942235839465114 140774179395539410)) (.seq (.w4 44828959713985246 211903001069098 146861302171107330 283097789438431314) (.w4 136025087009820630 154890279753548170 228740005805101366 68928287525243458)))) (.seq (.seq (.seq (.w4 208509171176114233 67908056549099430 83951786614916842 129837250130413902) (.w4 125189910950123446 74664332303207226 264377255282411458 45671129640929726)) (.seq (.w4 148975414003961826 126738650445451626 141941713697705942 130260162725355374) (.w4 153615391720802402 160519779287763634 63833021710276822 49368615530336458))) (.seq (.seq (.w4 110832990537456129 197105981564062998 149114540847994594 82931784497172842) (.w4 206821094372870654 72556392279381730 96338678536145230 121106817500546838)) (.seq (.w4 206113494351416462 63829237806991378 245661239612704787 110269881626988654) (.seq (.w4 119700874055452378 100844700578814750 215686417936747654 107455355239860734) (.w4 61997962506996802 84095006585456658 139968047171175802 146725658610441878)))))) (.seq (.seq (.seq (.seq (.w4 149116151620112370 260724862392799594 249602129897394114 13866793759215222) (.w4 161922734607634702 213540782396084158 87757153487097478 19637236872846254)) (.seq (.w4 3872078521107922 492591999687934 26248351204179974 143768071110853338) (.w4 147286267774179154 148838202591219218 141233997576605654 140810874463521502))) (.seq (.seq (.w4 98590882197080810 139408589089741014 283097789427945978 249598358917156798) (.w4 261177788312522358 167413760011732561 59884494981236142 238487497434009570)) (.seq (.w4 129416090050303834 83811388477999090 126738650445451334 75513619193991126) (.w4 160515033306566926 98590882197080826 139408589089741014 283097789427945978)))) (.seq (.seq (.seq (.w4 249598358917156798 75545041171844726 264383203805826229 129972670504438206) (.w4 26388289858900374 143768071110853338 61857474204734946 147286267727513314)) (.seq (.w4 249606506339176054 283097789447343938 96339499000467414 139967360067768186) (.w4 140810874463521522 284223685121477354 26778248151371546 155024153776029718))) (.seq (.seq (.w4 130821836999692594 147008138647768686 160519744933138518 21322951459242747) (.w4 22730704503768694 114631502589658790 210196208477472482 140816350487054102)) (.seq (.w4 98309445746233810 128707420342520570 139408589089741014 141793442698957306) (.seq (.w4 147008971816509326 280846041148493910 137438796837886902 147001090549784455) (.w4 96481682578575450 42155243715366506 18448946 0))))))))
def a7 : List (Nat × Nat) := [(489,67466515409466772828578277407910412422),(2017,113260234694734),(182,767585090751778723512493326358),(140,9255862992119926743677434313870057645202550464384586993280456030929107743329685530606352531082025606534056459183789745225740)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139967269915525681 76215146094333870 149115344099679618 66923774609917206) (.w4 78463037453960994 143627376484878034 44128819851894574 21041549494784302)) (.seq (.w4 58757907869800522 87613478241505354 492699475316394 272265336445273742) (.w4 26389063030345862 147142820099325962 207803628312531026 128852805026514598))) (.seq (.seq (.w4 266733329443790702 154741472016269646 130683423159818002 128852805026514598) (.w4 50174440404262766 46796995187771026 130679248463135054 177119870757410387)) (.seq (.w4 143060384957799206 132086988410781750 81278526136851002 35540487285838246) (.w4 136029171390809082 146157709184013906 157278955869245526 210200104080573718)))) (.seq (.seq (.seq (.w4 61856018127587662 156290851334064358 249602129895297010 250165238542044714) (.w4 141938299187826254 54823961545514862 37088359137214478 36385491985570946)) (.seq (.w4 66925475485781898 44123648640878306 272260603498926038 128144500480217222) (.w4 61435476594462686 160519744928155342 164735018976969739 13026710991871686))) (.seq (.seq (.w4 280846131357617834 283941991021091766 141938299187823846 634844723912558) (.w4 12738110696785258 143063726442355494 87611412417812174 142920029689552002)) (.seq (.w4 134616805760769546 61856018159837062 61293051040696254 128852805026514150) (.w4 283097789439876666 35259011138163154 130253655853045398 156856481435815746))))) (.seq (.seq (.seq (.seq (.w4 61998606948175810 62561367761815262 29309693422274286 56791439874523982) (.w4 31737865072481882 147145508827240758 148838202688737370 210195792072478450)) (.seq (.w4 283097789422573402 61856018164419494 137438728119980378 238591436714875830) (.w4 274375101785119414 203439808341285110 156719308767301874 272261458103308426))) (.seq (.seq (.w4 128852805158113414 116743634286611870 62561367716464338 280846041172739822) (.w4 209350886037327138 137436576307284730 283097789422574518 28641447006606999)) (.seq (.w4 138278651837612058 78039630993755678 132088448786175454 151086377541637330) (.w4 198799006006058614 123500528408402610 156715735348350590 283942669636800650)))) (.seq (.seq (.seq (.w4 121249278493659094 61856018179491918 62418985300987094 127580429480168334) (.w4 98871957678394658 142922894612958178 61293051040701962 137438728119980378)) (.seq (.w4 160519744928160694 49047261857090915 50033072654844110 70388099253574) (.w4 51165539575727714 203439718190351238 146723296365052938 134616805760897110))) (.seq (.seq (.w4 280846041172746118 128852805026514150 210195048917311034 160517524397559318) (.w4 130258934368240178 137437774767132610 196964780171232267 152632750545507790)) (.seq (.w4 270712924818837770 36384632968387142 283942433413335802 83813106591141846) (.seq (.w4 61856018179492678 61293051040696502 127587103935107418 210332779939433762) (.w4 283097789497020022 25650518808006466 41166516516885294 30048366444871686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 7108323375252290 140812137246429102 240457444404957382 60594710857715678) (.w4 147145517420056198 142646109670019162 210338591000697798 94373125401153142)) (.seq (.w4 116743634286611830 143627376484878034 160518722721750830 196435459747676722) (.w4 9506478601339121 30189099638390786 140245987359392578 130400728511090594))) (.seq (.seq (.w4 45814547279974470 141938299187823846 128852805026513230 141230286575443822) (.w4 55210979147058930 278172561344234610 78043157119174042 139969443235562486)) (.seq (.w4 204567662549602570 227647197618835422 240455966852845754 156714962220681910) (.w4 283942669636800650 61856018178181754 61293051040697558 156290885694852150)))) (.seq (.seq (.seq (.w4 44125096248807410 272260603498926038 19778515634294918 141940171661317978) (.w4 136030399747923822 207483353713542154 133352801248938130 234966298556960306)) (.seq (.w4 50036916778632710 40743621037852182 57491266141093906 51166420044023390) (.w4 146161875317755874 67633028376629318 61293051006617534 137438728119980378))) (.seq (.seq (.w4 142641801733544886 148838202669996998 284753118279176130 127723421918889266) (.w4 66083855199309338 219765619010767290 50036916740756074 634562139848814)) (.seq (.w4 57352280999002126 143061218388411982 146723304955121722 134616805770203522) (.seq (.w4 61996862990131078 280846041172739806 142779528641187650 272260603498926038) (.w4 196407804458766470 87615381007796055 222577624299671030 210200104080573718)))))) (.seq (.seq (.seq (.seq (.w4 61996862990125390 280846041172739806 142638791152832322 148838202669996998) (.w4 161609426581000130 284786458783843634 157278955866886566 128852805026514198)) (.seq (.w4 283097789439876666 178632168682229490 141234220769149942 266213220734146426) (.w4 160514874526995894 36384912133653062 49891549298101930 42715122648940550))) (.seq (.seq (.w4 155308210207923114 146157155152758238 156715670923579454 66929340934852970) (.w4 61998606787349878 62418985300985566 156290877104655246 142779528670285810)) (.seq (.w4 272260603498926038 110836765827731590 130258964363021590 137438796837885782) (.w4 4437509963226038 7114585416466682 150663632560783694 160514874526998030)))) (.seq (.seq (.seq (.w4 139965921151750062 128990334222404670 70645808962474 156856713354746390) (.w4 128852805026514198 283941991031709242 61998606787349878 61293051040696030)) (.seq (.w4 142786752677482842 117871028967247470 210195414046803798 249602129897394114) (.w4 29062297815652887 278590075128454890 211462386380246566 195562864252489918))) (.seq (.seq (.w4 52429612937583282 156715688103972934 121254011440009578 61856018179492930) (.w4 104077277515025462 143627376485664490 117871028905385774 210195414046803798)) (.seq (.w4 249602129897394114 196403522463008246 141230428446956055 158971267556904730) (.seq (.w4 206256718546017754 117874817075841286 157700833267092558 283941991039570054) (.w4 210195371134226390 283097789422573402 64249543272106318 66113322850782274))))))))
def a8 : List (Nat × Nat) := [(1428,37220980344878442509641969312024748061),(1824,4178532939844345070382842403741738),(1395,594273485657915096415519752270),(258,4460647271581507351030055705727027690854809678),(469,289609705605923494734945646212101007585427039296823374)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 280846041088725337 129975427972927298 57077548108715470 7108130332148562) (.w4 141231149879201318 266209256519830590 110838217546075930 142922529568792078)) (.seq (.w4 236651733938933730 66080243010700986 146582451549310574 156715688103972938) (.w4 142646109670019434 210338591000697798 121253985677020790 61856018179492930))) (.seq (.seq (.w4 109988217665162486 62279514783680242 280846041172739814 216776911372357442) (.w4 160512533809267718 56789365459689319 31737396894041718 282816134130896814)) (.seq (.w4 160515376935276166 194155197246803938 146865562957846202 45814027588931666) (.w4 272260603498926038 210200104080576646 61998362135039938 280846041172739806)))) (.seq (.seq (.seq (.w4 143030467474165570 16262891650357670 143912760028499494 41729908729909566) (.w4 3448177986437126 44270433405834622 146162030025703794 272261148863303742)) (.seq (.w4 128852805026516722 94366528320509786 173041511551665890 137438728119983030) (.w4 283946522215780486 201504869832920954 231057199617744765 273382680705042001))) (.seq (.seq (.w4 143063619061749118 240031211814457002 278596908537683458 157280291609444686) (.w4 134619949793350014 128852805026520966 114639323724322646 143627376485402338)) (.seq (.w4 139408099468451630 158967143361254862 237217870731616042 155312526580322922) (.seq (.w4 58476544541262510 493098790749662 215541196488900610 87051035091207082) (.w4 270290617883760166 146723304954990194 157278955884974158 128852805026514198)))))) (.seq (.seq (.seq (.seq (.w4 283941991031709242 66929315171866454 156290868514458810 249602129895297010) (.w4 158513846001536890 18652027326498782 128990329881301410 19217184994954518)) (.seq (.w4 41870315519280310 132087542354608134 146723296365056422 142638842606457218) (.w4 210338591000697798 61997743458422390 280846041172739806 134615474416324418))) (.seq (.seq (.w4 270290703678513030 283097789439876666 155273473565331322 40747439351336954) (.w4 41870697718422122 23432884153155682 146159912747865006 280846135652978750)) (.seq (.w4 44121269214056258 283097789439876666 163651179807048014 36382128987772349) (.w4 49752370777884066 41026221248937986 283941990935760966 250165238633923814)))) (.seq (.seq (.seq (.w4 141938299187826254 198798218891992942 46798197882424450 176560112043232866) (.w4 281123148030870922 54681253856483430 163614801380576974 146160720064348494)) (.seq (.w4 130257023112777790 156856730543919490 65515343282111766 109988234845556126) (.w4 62279514783680242 249603216406021862 2185625366630386 142638791184813810))) (.seq (.seq (.w4 142779747572063174 141938299187830274 158581958761062254 216954309457288493) (.w4 157278955866100266 66924607988502486 156290868514457414 280846041259643702)) (.seq (.w4 283097789439872834 142784175693176710 47046499603652098 49898597233790562) (.seq (.w4 167831110615762258 146023723627773966 45818691922628666 167865307151008998) (.w4 141234349591566269 163895447506193990 16401752368153106 125893903295516666))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76215146064579014 157278955884056062 66924650901083990 173041511551665890) (.w4 137438728119983030 44129867821285438 51302746781061078 283097789439876666)) (.seq (.w4 142783020347490926 136028776252120578 143908820418400810 237917967577845782) (.w4 3449346256994306 278313792914259974 139968425191866738 270290703671824794))) (.seq (.seq (.w4 146723304955121722 142638842587979566 139400548907948998 272265336445277646) (.w4 270330170217402502 242707470236718421 255931910824857150 281123148030870258)) (.seq (.w4 147005033332674870 156719764024660058 148838202552026390 141938303439933346) (.w4 140245905958444910 231837235702599410 232432272145188830 212018921673122)))) (.seq (.seq (.seq (.w4 242710266341426314 240595016361378722 160515471436618518 146157709222025798) (.w4 142638842597150790 148838202669996998 210338591145135858 94373125401153142)) (.seq (.w4 69737489269458658 89722019341995254 61715478203533042 280846041172739798) (.w4 196403419397427010 15523402555133574 176977934934807530 154604522827225162))) (.seq (.seq (.w4 51017831447204674 774066962236550 3448195169714178 136023158346292986) (.w4 88316993935969962 208931344976514610 130822588697745530 196403419167006210)) (.seq (.w4 146160651276585814 143627084506533950 45814246727687982 272260603498926038) (.seq (.w4 134624047070777478 36246514462859142 8518481634723138 10775095849189886) (.w4 143059659060873878 3448178186457006 3307994749010574 249602413237833386)))))) (.seq (.seq (.seq (.seq (.w4 210054534671306562 196403552453071154 148838202552033070 134615766374617026) (.w4 128852805026520966 97602231198392174 143768075405692490 56479167022568910)) (.seq (.w4 95354014242904166 141238318143311430 146297415889526398 45814542984745034) (.w4 125612140632674262 283941990895130062 283097789439876666 94935246424283599))) (.seq (.seq (.w4 250165238543617606 141938299187826254 214457413103329134 211599657777696601) (.w4 214416645239279522 70645934002094 101966777846274510 208927157348142798)) (.seq (.w4 127727991695809254 137437774765035506 142638842606719362 2185324577364934) (.w4 148838202814435058 128286578143858626 51446258637900027 100983071436378082)))) (.seq (.seq (.seq (.w4 146864046738442970 250165238543618134 2187424813354574 148838202814435058) (.w4 280105216340594626 160514994685152382 182191862163246666 10767326248370470)) (.seq (.w4 9077853614309390 141231029496381682 102108159585487062 80857958610438570) (.w4 45814246632394838 196403552453071154 148838202552033070 136023141258170306))) (.seq (.seq (.w4 250165238765391602 80892786558570062 176555512054874373 94931714921305030) (.w4 270286533311529082 70375210942650 283941990901547270 143768071162105422)) (.seq (.w4 6161334858618318 216666168681759033 214416645268250114 101969698481438894) (.seq (.w4 77200888366041942 48628833135827686 128284688135816546 154883004074892214) (.w4 280847651773813038 148838202552028714 75337666 0))))))))
def a9 : List (Nat × Nat) := [(1641,26254849379652886078484622013110673422),(1192,21923951964204915829595359380467555138148390641674),(1724,4549904706194319139119135078753500035499270151),(1395,927847635372367950),(2030,280424740889238011205980394952388438761503),(1920,93699351947991873368252494),(1523,5760714417070904484976355166068748),(565,4995715407846122484250867662812699591854112813),(1254,1761886832141200226161008045410301463746428940),(574,862817445344245940812070217717223454901634461351621401206323201433629)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136023141200498649 250165238765391602 209032823375859278 206822451589748890) (.w4 270292889856183186 70375210942726 6403755660352218 102105230400621190)) (.seq (.w4 242281942187839182 44263424121965006 142641638716149366 154888016293731270) (.w4 127587103984259062 272265336445272126 142786821395386502 221597554560962478))) (.seq (.seq (.w4 104222421847444778 77483368467991138 101968242494606126 102107425154467706) (.w4 11054503936890674 160511910819725322 134619335450762754 128852805026520966)) (.seq (.w4 143768066815762286 139935011558593998 142780838456008634 133355313671872443) (.w4 196403359267884662 148838202552028714 136023141258170306 250165238765391602)))) (.seq (.seq (.seq (.w4 214453058144767566 143061226928414193 146723296348670614 128852805026514198) (.w4 134615474366778866 141938299187830662 69597064188501870 101964510123199286)) (.seq (.w4 221599896541137750 249601910721938790 127584526948962242 134619558708711386) (.w4 128852805026520966 85746783388245870 112526350267255638 160515376932916906))) (.seq (.seq (.w4 274656392012697162 29766096908391482 9359045123572018 31455045551194370) (.w4 45814246632394838 196403552453071154 148838202552033070 134619558708711362)) (.seq (.w4 128852805026520966 208229825318461294 240735839891294870 57637063301205674) (.seq (.w4 9640532985446510 130257035997937930 142638842587978678 148838202669996998) (.w4 283941991156748226 141238640354725878 214378674504533882 249600630915795090)))))) (.seq (.seq (.seq (.seq (.w4 283097789439872834 142779141980495750 275923231247211227 9928347489605366) (.w4 215544396319360306 20760392345650582 70375187349986 6544398438563958)) (.seq (.w4 241861404606665322 146578388335267342 130257035997941834 125609606496983990) (.w4 196403552453333294 148838202552033070 134619558708711362 128852805026520966))) (.seq (.seq (.w4 31457296237666158 214378674504536026 139966088680770130 17944586120008266) (.w4 218781358457554226 41730278097094038 4151758054162454 44267001709920358)) (.seq (.w4 146301079694151338 125609606505631814 280847651773813038 141938299187822654) (.w4 250165238627631438 80857997323472462 140248018982863742 283941990902072226)))) (.seq (.seq (.seq (.w4 242281942065777491 3875342671743438 128566807325114382 137437774624784658) (.w4 143767675968101946 11755473927083470 142646109670018842 141238709011291078)) (.seq (.w4 143024767953077118 160512456257901998 139966127476510378 115200362479687138) (.w4 45814246616534074 154745200059817530 11760151067824118 142646109670018842))) (.seq (.seq (.w4 220509099327429574 98030277080191441 220468391516376650 142638404504848634) (.w4 142786821383199686 58622525122252570 51441280761792078 124908311357231570)) (.seq (.w4 146863720213974662 250165238543618134 141938299187826254 142786847158378350) (.seq (.w4 223280654754153343 160515583109046006 152773272195663326 223283978890450522) (.w4 206116981721597914 104782305035490786 61715297858816902 132087271812040566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56794283142874346 143060664130930250 130819307325426134 147145526010515518) (.w4 148974825692139126 128852805026514198 134615474366778866 141938299187830662)) (.seq (.w4 124940665345613678 242319312574683877 124236513934643849 103799912989267681) (.w4 169521798737366058 17944288618187178 21747732415059866 146159835218219659))) (.seq (.seq (.w4 212584235158048830 21752619947459070 143063619101593482 9224982249276590) (.w4 212379697349814 165859235256795138 242283617042629866 142779141979835870)) (.seq (.w4 249601910727053374 250165238543617858 196403552425938510 134615474302689070) (.w4 141938299187830662 126036976045367150 124948014038323262 101264615163235121)))) (.seq (.seq (.seq (.w4 138276457218642926 168399120080505458 127438334968405938 148974825692139126) (.w4 130120378725633522 132084458606366230 2182996605472222 196401319017121046)) (.seq (.w4 31456175251194042 272260603498926038 143068296372097158 33046790613304234) (.w4 36525288821687005 280982969034809002 8797091799434154 141236557203833074))) (.seq (.seq (.w4 15974149475602994 42854571646976018 218783686330090682 146301075212796494) (.w4 147286267793838146 155027065884181782 2185324718919670 7811078827869414)) (.seq (.w4 493712957833482 272262664967233334 283941991025283206 283097390102286294) (.seq (.w4 42612146541888110 49189395010617781 242142733669564986 211888863878513234) (.w4 41870401396342790 128990329754419450 42296616961775514 42573092389716510)))))) (.seq (.seq (.seq (.seq (.w4 146723300660154422 155027065935562006 2185324718919670 4857008904932978) (.w4 49892902067044574 196402998519988238 134619739225005626 128852805026520966)) (.seq (.w4 31455496633786222 52426369088196118 205797329880024742 249463715851471302) (.w4 273528924421429830 249601910681567418 146303325875539778 281267806965141578))) (.seq (.seq (.w4 132084458664431090 44122768135359966 45816046088553342 133353101829807674) (.w4 283941990932742506 283097390102286294 42861241952404667 19492144285287586)) (.seq (.w4 237956386076426782 66645216062150429 61715263499078262 117730626417528210) (.seq (.w4 213573092217654710 137434132521747974 146723296433606258 160514917375739274) (.w4 26537265301622354 44121402577190926 141231368918860110 196402998479753778))))) (.seq (.seq (.seq (.w4 31456394183378198 148838202552028714 142646109670019010 54298125579787206) (.w4 154885903083438809 208227128083321142 71003946320464502 121957290995682554)) (.seq (.w4 143064018562122754 54258293989513798 270286546142039834 128990806640496558) (.w4 137437774624785006 127587103935238282 26537600094897382 31462089551446030))) (.seq (.seq (.w4 45816046203502654 250165238765391602 141938299187826254 269590000137903982) (.w4 275361608438976754 81843215445984002 163048290851422394 36666425772677702)) (.seq (.w4 150664104862352758 280419804379550662 147286267793182490 148974825692139126) (.seq (.w4 154745595100860778 44129773340528950 45248234254827838 31463407845049738) (.w4 148838202732908018 37128177775611842 0 0))))))))
def a10 : List (Nat × Nat) := [(1586,699662754489799822513116011495613952278588),(882,91278585119637444474576903),(1186,124249857381665569478779896468975329730373978587254284429855637511),(1720,12913288368378029391902),(223,7600927816325853200429),(887,33898133432209115768564307336515166220),(916,911162256478263249551850078255),(1690,50014536098315648384278324129344618506),(256,767585090751778723511486636039),(155,7600927816323571245101),(263,7068247710268837511002023165239676428541293208307924720570580670859296813)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128852804928212949 139966445210640238 132048081367663214 262694774913963994) (.w4 104359353833818966 146299885647894262 280846041148493898 45814598810540982)) (.seq (.w4 283941990895130062 128852805026514150 148838202579289522 139966445352587202) (.w4 151364299516641902 249601910730727202 128852805025861770 60594005416451950))) (.seq (.seq (.w4 148838202592661474 283941991156748226 117589755863670563 243975778536557839) (.w4 123505716772933598 125609606573661986 134615474320119246 51300161114414982)) (.seq (.w4 31459160260550202 283097390102286294 61435476407420802 110130200700849190) (.w4 127867814402628339 130398426355800782 121815157502843634 61717131782458598)))) (.seq (.seq (.seq (.w4 109426740886046418 281268657365126190 21888950876180098 280423034108186810) (.w4 196402998300842086 283941990895128638 272258236780056650 250165238530248838)) (.seq (.w4 283097789429255758 214807454007630774 146723296351945370 134615474366776598) (.w4 250165238542049158 272257631196352078 23476615642157190 270430801264053669))) (.seq (.seq (.w4 123503161314709690 130677770966997238 249606506339176054 21888950923104066) (.w4 125609606573661986 134615474320119246 51300161114414982 31459160260550202)) (.seq (.w4 283097390102286294 46799365099717274 45813928738623986 281123148068619494) (.seq (.w4 148838202732908018 23441457033056194 31461690007160486 283097390102286294) (.w4 136024940785340603 129972850947329634 45814542984879306 281123148077139174)))))) (.seq (.seq (.seq (.seq (.w4 134619949793349106 160512933038071686 250165238530250998 137437774711033422) (.w4 66641075558878838 283097789441577614 139964147362371022 98165181095051886)) (.seq (.w4 143768075405692490 281123148046868270 272262664967226238 283941991025283206) (.w4 283097390102286294 238163975688621962 150666282394392822 21888950806055334))) (.seq (.seq (.w4 283097789533720182 210899435246817090 142778540818893130 112383542470444762) (.w4 63691824588721282 249601910810680830 134619739225001794 128852805026520966)) (.seq (.w4 196401658345365358 270181461267384718 256076140026469481 139401850296143318) (.w4 42154839878337134 3448070651058250 45813885854224458 3588812435031274)))) (.seq (.seq (.seq (.w4 280847651773813354 1903888368340950 148838559157657146 256111410532519874) (.w4 205408638553753533 256075929614751358 220047373076336546 158404718303579502)) (.seq (.w4 775591648888170 147002086971736182 253542951243417214 3448070651058250) (.w4 1903789487362122 165859239548617910 136024764884389878 112383241751828050))) (.seq (.seq (.w4 129972421368287698 141938299187823894 283097390102286294 121005049504796402) (.w4 200447686069393661 100983427949330554 44829251696532150 101404927401070286)) (.seq (.w4 120965754658294134 143063808088934198 59891538866013546 112663789109317594) (.seq (.w4 156856124941340270 81702838797403414 13018885670111630 212401206394934) (.w4 4151779575660646 218776543760416958 165859235253519522 280846045573746346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148838202814435058 128852805026516930 125612673112285038 117875842481624526) (.w4 85219733974882018 64958728373865302 81706682731269750 206080247924723246)) (.seq (.w4 130255713261391126 121775529053851634 130678346498117218 231728584829375490) (.w4 122514558583771246 136025198472006006 146441340264059794 81702306258292342))) (.seq (.seq (.w4 21888933684514350 129831915713266034 71642405733550 125612673112277090) (.w4 212401206396182 196403552463421542 128852805026520878 272264915536117814)) (.seq (.w4 141938299198705394 135992978756280174 102106862681134674 285351075420246482) (.w4 176278070046953434 42439029305052526 70375225492958 44267001709920358)))) (.seq (.seq (.seq (.w4 146304863458099254 249602318733611082 250165238543617858 141938299187826254) (.w4 125616873579028334 196401658489933814 21888933684514350 265501291120205311)) (.seq (.w4 141230853545591542 97745181494415130 134623651921464050 128852805026520966) (.w4 155027065884188526 270189364060295158 59323267381924313 143063150869808858))) (.seq (.seq (.w4 87753202144444742 142784794160465562 147008447741237670 137434489085956182) (.w4 280846045466267954 196399832997103890 136023141376790410 250165238765391602)) (.seq (.w4 11297167632698958 7108057067880466 98026665100640986 136023141216227794) (.seq (.w4 250165238765391602 154745595321847374 280847651773813046 62561323727294026) (.w4 142780232886457514 129972670453060274 58903700643188394 26388294099337326)))))) (.seq (.seq (.seq (.seq (.w4 98310034050319090 272260599062268666 283941991025283206 283097390102286294) (.w4 196403552453333298 139964100166623022 57070787859947006 31741365484322918)) (.seq (.w4 104221249187024554 79173034207678434 114493462265269078 143626581961938090) (.w4 142638842587978678 148838202669996998 283941991156748226 139402975706025974))) (.seq (.seq (.w4 79131709226287726 143061694978395506 275919876940305074 17099722966372970) (.w4 59039382807971410 59885401425774214 249602413164302298 141938299187826498)) (.seq (.w4 250165238765391602 154744701968649806 81706682731401526 139969425816620922) (.w4 58447563279375870 165867494478775938 142782212819060178 148838202631719354)))) (.seq (.seq (.seq (.w4 142646109670019010 143771983801686982 21888933865919950 70727452422147714) (.w4 76211396699293418 165863160913662642 158401844883161198 98874405735043334)) (.seq (.w4 157278337406406262 141938299187826826 250165238765391602 280846045585804878) (.w4 196399832997103890 126877837448646538 50315148002299522 4154944920424034))) (.seq (.seq (.w4 44267001828546870 87756200100692338 269163889087811242 63124223220321194) (.w4 62560929671613618 94788573218539234 94085895123962498 146301298654910234)) (.seq (.w4 148974825692139126 250165238543618410 141938299187826254 143772009576865646) (.seq (.w4 21888933680455470 141232223509876354 270149880435901434 211627140027854) (.w4 22736940702178974 146723292051341366 134619739225005626 177160947904487302))))))))
def a11 : List (Nat × Nat) := [(1992,940910599784101265016479293518),(835,77078356183470467787800722),(155,927847633828560941),(539,2746553811982074647726657234111046571329351003164376154246),(562,90060328753388568255923492599811424371),(1919,8670897562281344655438),(694,581894085264993733624803737662),(696,8670897562282418397262),(478,40047821168400345033862903147839512654),(702,510089633387092501589129674799),(1471,581894085264998237224431108158),(1088,591806370771241971381911314510),(1258,18818260984876747392083852447887142563008087203850)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125616847803847593 191584312334161358 64533277410269806 142780009610022570) (.w4 137437774624786298 250165238633140362 21888933868015182 141232223509876246)) (.seq (.w4 270149880435901434 177087621011412430 87613443868526246 35818320141814206) (.w4 128852805026518782 139964100166623086 16826544966049278 49048649166029366))) (.seq (.seq (.w4 20760229130738402 4151758054687202 22734166104670306 146722677765767222) (.w4 125616873579021590 196403552453333294 44125473964760878 272260603498926038)) (.seq (.w4 53594438150197382 193165331717231921 61715289263511802 168394730604136306) (.w4 132084806497929002 160519345496983026 143626581977011966 148974825692143406)))) (.seq (.seq (.seq (.w4 81701945512234946 270151602545299322 223565809371286242 94228604116602850) (.w4 143768066815756618 270149880319123246 207099365211704034 250165238765391602)) (.seq (.w4 63686387361582670 159144908605034362 36100117184450449 100980060600075074) (.w4 96479317101576202 10348571238531386 128423175228294134 154745595195363414))) (.seq (.seq (.w4 139409053006106614 98031904959562350 134621727782928718 128852805026520966) (.w4 129553789756350318 227079956990068110 106189641210726074 61433823041228770)) (.seq (.w4 94085899451960398 31177663924869558 118294714480659266 11752978428267362) (.seq (.w4 283941991085969178 81706352017999078 137437774765035506 272260603498926038) (.w4 87617725960097926 196399832997103378 31180300911808939 103936527178074746)))))) (.seq (.seq (.seq (.seq (.w4 249601910738589410 139403156096749506 71006371949412974 103797005262848886) (.w4 66781989128963826 130255219238181650 196407804458769334 208190786204274554)) (.seq (.w4 164737196772236766 16961768707530398 51158079296180194 124904626342268522) (.w4 132089277501342342 270009228695114154 130257023112777786 45814246727684082))) (.seq (.seq (.w4 125612539970264634 280846045466269522 196399832997103890 11754571973988234) (.w4 283941991085969178 283097390102286294 160512211514329827 139969752340433634)) (.seq (.w4 209069895374052862 231023604598247046 137434488972444678 280847651773813038) (.w4 11755452340182526 250165238765391602 143025579832577614 49051324916893338)))) (.seq (.seq (.seq (.w4 774384797815750 165859235257319426 139970649984926954 126875204425679878) (.w4 128852805026514198 283941991031709242 196403552453071154 206814407135403822)) (.seq (.w4 61997743458425782 149119613243952174 130261184931762538 93766711469739842) (.w4 83250534578592050 129834256489973654 213577043535267894 58478206728605282))) (.seq (.seq (.w4 3588808155922438 44267001939955682 130119416531189814 129976346986482026) (.w4 274513322263120626 147004578007681422 156716005928276054 250165238543618422)) (.seq (.w4 134619949793349198 280846045466271622 66923233386368890 74805473399605626) (.seq (.w4 78464497742843026 102107145995224786 156856481431620666 11755731429429714) (.w4 141941374382446326 196403359156739950 22737589242207867 129833062592480722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20760074668803246 3588808100742306 1901307014479970 142638842596626494) (.w4 148838202669996998 154744701969436402 114639255055568886 274512368880259538)) (.seq (.w4 152210941641034898 283097789447344270 22772533059194486 142748137648100017) (.w4 22733096597262982 127724525731778218 160511464225709690 196403097275404246))) (.seq (.seq (.w4 114632726542749562 152210941641034898 141938543886278142 11790958806638446) (.w4 35261795377287049 126456930425969110 44969989220670230 70723854371718518)) (.seq (.w4 143627063021869794 155027070077571430 109425272058218574 130678118844925858) (.w4 94364844826496942 149116014021773026 206814407135400298 137434132603674110)))) (.seq (.seq (.seq (.w4 47499699077579122 45530112936968194 143768405977792534 283941991154652622) (.w4 142641776061259322 68794086880385990 92396525564924925 126456904763379682)) (.seq (.w4 35678033511911314 8514753534299722 126875062656368934 10766561749174178) (.w4 3448177986437126 132082530107724394 250165238543618102 134619949793349198))) (.seq (.seq (.w4 143768066815762310 141232442628579118 94370479580061270 149116014021773026) (.w4 206814407135400298 283097789533724158 100951599028964982 26389380817427290)) (.seq (.w4 123497483406344202 7111609005836982 127019734359808210 87616355890171786) (.seq (.w4 273246143874538050 66923555561603406 109425289186577222 270150254097796142) (.w4 154886328271966074 130256477698330614 157700549970173742 141938543886274934)))))) (.seq (.seq (.seq (.seq (.w4 196443014593847150 41166061249691941 30048375034806290 128423896581210946) (.w4 283097952647057478 251674482503388694 142645130425343326 142783308023531114)) (.seq (.w4 146723304937947718 148838202782453366 129975024277196738 281131549133406791) (.w4 146579522355135106 280850129868492874 166740364993692138 109710560914902037))) (.seq (.seq (.w4 114211845734209270 156856730514169182 264207695425245562 235528548377757998) (.w4 113934845992834902 157278337505103010 141938299187827070 142784175695404910)) (.seq (.w4 118715449669618855 197107622194776338 61716732333198214 138278836580322486) (.w4 38640139538468402 211117006586578 143067342810187354 57774338978160126)))) (.seq (.seq (.seq (.w4 129976158017755174 146156407810104994 143626581995491390 283097789439876666) (.w4 21888989557883210 34836722635972334 283941991076007870 280850129980427874)) (.seq (.w4 270153294875238023 249601910711453290 141938299187826498 142782535006494574) (.w4 95775380775275687 39058872849862546 264523438844611018 59604149665337310))) (.seq (.seq (.w4 142781658967772806 142644082441789002 249601910726660154 141797213817212866) (.w4 113966134832076238 109567624527418849 122515713849886418 139402863905905323)) (.seq (.w4 127860667474450982 263954338415054682 279437708499027654 148838202773674878) (.seq (.w4 117590069386612670 249606575057080130 61155662675021430 143068382369877978) (.w4 113928424935592402 39619353226183682 272265061442454258 247671434592194694))))))))
def a12 : List (Nat × Nat) := [(1196,120899998421870395220172939),(1395,113262650613838),(155,284749785487475933692517654542),(145,517290014079094762477991224259380056023071),(1184,48048148771203838676144401329303341055972342997002),(1919,344405969359512260679111469070875913748576),(1953,716012257905005532920139129816535118635018),(809,2341937568175553992312330190303891201788607819100711149600),(1706,154449682434790231746617506),(1759,79160877947125188275288492313259108588142636967178931233972941233834797645831)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129549526129119149 6974977640956190 249606437496750374 141794082640564034) (.w4 280850323234952654 122234243219364735 285911744612736546 128283099106185182)) (.seq (.w4 182608083116295786 275916470871985774 21041880190747374 70379534615014) (.w4 47500360461516814 146726388649755986 283097789447999866 10066683955187630))) (.seq (.seq (.w4 10344418253541686 137437774762934602 196403492211854870 247671366004969202) (.w4 21181625559745625 22592333375799862 268462245991352010 110832715727572954)) (.seq (.w4 156295270874291198 109847505986196962 61997412784737458 94508103263389418) (.w4 21888577255836274 141794082783960814 139409147437848014 283097789429255438)))) (.seq (.seq (.seq (.w4 93633309757348790 141231171489958370 280849275397014126 196403492211855170) (.w4 179832056916938482 217510430506032801 492591962588494 26248351204179974)) (.seq (.w4 160514694149247990 130257023112515642 283097789439876666 155026206755848814) (.w4 11611158475906770 126879040020356846 32303177291727838 32022058566094818))) (.seq (.seq (.w4 134621401370794878 270149965303488390 58907059414175342 492591962587734) (.w4 26248351204179974 141941374252159050 196403492307410798 142646015313908022)) (.seq (.w4 81559859336221687 102530470852200719 105066550304511714 62561165853789066) (.seq (.w4 94367374365755106 130257010318314110 206781040739946482 81559859250531610) (.w4 46799567994946562 143063911208918014 128564689927603086 126593583635045246)))))) (.seq (.seq (.seq (.seq (.w4 130252852572655202 11614714965987266 249606437506322350 141794082650398510) (.w4 247671460355184078 160512099809696757 272260276958859234 134624047070777478)) (.seq (.w4 252172388519583622 160512099809696757 206817340578533346 137437774624791550) (.w4 283097789439876666 196403492443852530 272968877889199103 146160337728373662))) (.seq (.seq (.w4 146864046738706498 122234243219365455 142922456444116514 171211069473754758) (.w4 160516231778998738 157560422271356998 141230424163028930 280849275397014126)) (.seq (.w4 196403492211855170 171246305623084786 61575067151176025 110552782575699674) (.w4 272828277816364678 157278526507258626 48202944214667646 36099515803698838)))) (.seq (.seq (.seq (.w4 129971407651406574 272964724630952958 146582833752514210 278590380174541422) (.w4 21044448806247350 34836988729824066 53269467907556442 212843557224462)) (.seq (.w4 196403492410032438 148838202814435058 243654193971662786 81560757038685662) (.w4 32300230812438418 143626581932576326 11047903597888514 143063967147691630))) (.seq (.seq (.w4 155308210261139022 17104082358964294 137438728218681070 146157138096489046) (.w4 10766420043170782 56928655490090474 141800576523108358 272265336445277646)) (.seq (.w4 79208661030867078 139404762226825997 249601859080881038 134619601911091138) (.seq (.w4 179833319504945030 138278102060699537 127862699171972182 130817318745870302) (.w4 130683083996205018 116184283714097922 61716268526144758 109566301553362642))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210197750415297574 272964724573147366 143912502247758846 26393018724582402) (.w4 53270610424038490 56928835897853074 492604831629322 11470433876246534)) (.seq (.w4 146163438662123838 156715168412536902 157419667605361014 141938299187827070) (.w4 141230424017543022 280849275397014126 196403492211855170 8486992006549234))) (.seq (.seq (.w4 148838202656097558 283941991156748226 142785404057062567 38495695429767610) (.w4 78043157118916514 140247396182856114 32300230815846266 114634161161175966)) (.seq (.w4 10206025671706402 47782174745495266 9078764200198458 70379482056414) (.w4 156296194217672902 188378380184917846 154886878141292238 278590526198324094)))) (.seq (.seq (.seq (.w4 143627080211170270 272260865491410734 126883485211234438 134621401370788170) (.w4 187818530345295750 141935588866855378 187855356341198702 162876016560118929)) (.seq (.w4 39482172044547290 61994874435996694 110832659850921102 210336946128884030) (.w4 146159715049346902 280846041148493894 137438796837886902 30755451235667938))) (.seq (.seq (.w4 32022058565832570 283941991076007870 77343172092138319 251151539209965526) (.w4 129552721361832546 11048101343330598 26389092963254290 154604853419246298)) (.seq (.w4 34556360081871154 11614714932957090 140245901564251718 30755451281671054) (.seq (.w4 32303507993594258 196403492443852530 283097789560721290 137437774765035506) (.w4 118152722996958031 30755507171431246 141941374252155806 283941991021092718)))))) (.seq (.seq (.seq (.seq (.w4 206783862454816702 142746604373216538 272260633378494070 139403980659429510) (.w4 103936527145835074 249602129829631714 118052207816937078 25650222325765749)) (.seq (.w4 126596225008340554 42861241970137134 41728993886668102 19070524525182994) (.w4 148838202686640190 141793374116450242 128431623346132430 240274286518669618))) (.seq (.seq (.w4 126597169781612086 168115282992631774 15839644223741062 11330675674907030) (.w4 16958886674236586 18648277957935598 146300525507313858 128423312595685442)) (.seq (.w4 118153105186818330 125612183581822786 134615474445422582 141938299187830662) (.seq (.w4 196403492201111406 25829625199038330 79730228961675458 26534804152191390) (.w4 17240344471470622 157700850522325474 139969425928294782 139400548949892846))))) (.seq (.seq (.seq (.w4 148838202814435058 140773110003994562 80013177066160862 147004526473185498) (.w4 141938565369106522 14003857980759918 15976138145858326 19210669308183270)) (.seq (.w4 14293296843653662 23293521184758370 2185032424427482 78463595962240890) (.w4 61433956011936954 103657886929585890 125614618729712522 146725250631014134))) (.seq (.seq (.w4 137437774765035126 141938299187826830 141801684739891054 173889668881126862) (.w4 57069636827319874 14003859137429958 154604015777547030 256920637012283702)) (.seq (.w4 279857309720711130 61574693519168994 80433357995969578 4294926618003690) (.seq (.w4 25544612221226526 19351423976670402 130257040292905514 272261470977334198) (.w4 25587677967487110 0 0 0))))))))
def a13 : List (Nat × Nat) := [(579,7416433385880790778002),(578,189339914565515174747717297990958959695175341516669043),(1791,14020656012787977183310),(1939,34714745358573609077658447243588778900094118518813),(1216,2243812952575303680629877896685374143418757668024959098902),(1277,8965444077100260634202506422501437),(1979,7600711643541457461279),(1334,1188498910352657405932699787342),(1759,8965444071357715408084777676652602),(1235,7600711643541457575967),(839,76473819446131920788013202),(189,149916136770212030999552145),(48,2709677374029484157662308801879109466703497639856825253895),(341,330766778826404265639944156965934044856387645265526815),(101,38733127631097359731994189612820241083990926417942),(566,577170406061358006461261025095225927057430),(838,626463553936472227609943064607),(1098,3488765114241395678223353002663943),(181,8559179942102159656995326440739594649252047448354858673117978632812470294)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139972097289686769 154885886031896302 18613313574080822 156254276430792114) (.w4 61580680780385122 280846041148492842 78464884334042423 79728601270915302)) (.seq (.w4 263110617898224822 149115563180494454 154890245393944938 109462801454403894) (.w4 77339048991592849 142922989145624534 634175569593538 142778660843487958))) (.seq (.seq (.w4 154604350844374054 16959664267009718 157278620876735650 173887160621928826) (.w4 278594129620700738 2185032632045378 272265336445276026 140253546604990598)) (.seq (.w4 27940459948249082 187818531195263846 66923998109441810 61715280780658390) (.w4 635769051350186 138278462828249494 15698872135655094 146723296250627506)))) (.seq (.seq (.seq (.w4 11615642543266742 278594129727262654 134619661779014478 141938299187830662) (.w4 99011542862241646 169521970565548642 89865247969974358 102106119625181818)) (.seq (.w4 110129251598534370 152214008294738990 116182363632507890 87194903534963894) (.w4 39196681160822746 155025682760532510 156715688111181818 157560422280794254))) (.seq (.seq (.w4 134621401370788170 81983506286583686 137433763263483786 130260162861010882) (.w4 142605600617467162 246643846478760086 61995145174520610 6967753419194374)) (.seq (.w4 143771812027634010 146582554576227366 137437774765035506 283097789439876666) (.seq (.w4 196403492190227966 278594129808789234 35118900783058810 23297786131711050) (.w4 26671152188166102 39480187747636002 211117027688710 6967753399797470)))))) (.seq (.seq (.seq (.seq (.w4 277468697984700762 143627080211173366 272260865491410734 11619482248220806) (.w4 283941991076007870 246682939406356362 243268676552822689 16958869530805322)) (.seq (.w4 187814386533473974 11615320314414514 81983506307551166 249602129743777674) (.w4 134619661779013238 141938299187830662 94368877635510126 11054503870696470))) (.seq (.seq (.w4 26393967751138914 35119494484266966 71006961512417890 242990955390241918) (.w4 114630892704303534 157419680439274518 196403492443852530 139965934107431758)) (.seq (.w4 141937951151955694 95775836050497390 155027065884183590 6864554017233762) (.w4 15664466290481917 211623793991350 179969259419402242 191896431069171677)))) (.seq (.seq (.seq (.w4 140810573836652378 38639864440229450 108581581633688570 94085895093290730) (.w4 142778892801344854 279862510791760638 78745397238370650 143904290206975710)) (.seq (.w4 2184770495781730 143626581995491194 11615384970796846 283941991076007870) (.w4 139965934107431758 283097789429260014 238307092678384566 140810024051219602))) (.seq (.seq (.w4 141796947297765986 118153105176073678 249606575057080130 89129869011914358) (.w4 151085578634337442 149115863817721534 118153105132817986 61293051005046390)) (.seq (.w4 226800367360870902 156290868514457934 110833703656558578 353047596734294) (.seq (.w4 25688811454798850 187821099780608766 61997421374936542 210196208523085534) (.w4 283942424946348018 81983506307551166 283097789429255454 96057229311679414))))))) (.seq (.seq (.seq (.seq (.seq (.w4 83076035353710898 61715942221745230 156859148523865962 41414560460639786) (.w4 187815395978051606 236932392855345618 247632831425089370 61997421456988462)) (.seq (.w4 210196208523085534 86209934572194122 118011723441834666 130257018817416478) (.w4 11615384978788338 283941991076007870 139965934107431758 283097789429260014))) (.seq (.seq (.w4 99009605925706678 146161175228517962 146586733486740270 160514543775550503) (.w4 151510552846077542 160481482142322190 129550286295209486 129690942149171510)) (.seq (.w4 106471112092487742 205127678937962075 84621205627931778 249742893012945090) (.w4 91413897129694382 95493106898374614 109428957118270050 58477953309151550)))) (.seq (.seq (.seq (.w4 211434835477830 57493001307488274 122655459377874510 61996772790045050) (.w4 236933449342455770 146162296336226878 147286272089067590 148979202165116534)) (.seq (.w4 141793373991411258 128431623346132430 141937951172266266 182224229114781550) (.w4 109569166334301665 236511292716025562 182188511994513378 118010885966335606))) (.seq (.seq (.w4 278594129795287442 280846041290837954 66893715257498550 206117269485718786) (.w4 249601910841349978 139967626468593602 85364271629049582 230741566863509218)) (.seq (.w4 252836755477957758 285346617126358558 277751143445499866 143910788692378046) (.seq (.w4 39340867653276462 58476875253744886 16959664101197278 56928316187672582) (.w4 51441276476130910 45959012792729662 128425460052594658 146582563171799098)))))) (.seq (.seq (.seq (.seq (.w4 249602426123259978 148838202696470338 11614689196183490 283941991076007870) (.w4 278630349263015818 30333668237706393 7107911269945646 173889668882301898)) (.seq (.w4 134624047075102778 173922344994021254 64812244293718481 29348037796889550) (.w4 29909321385709986 40886128005547746 155310233079316686 146582554579508942))) (.seq (.seq (.w4 280846041164353622 137438796837886902 141231008176869146 196403492443852530) (.w4 142786022532092323 210198562250492026 137437774765035506 148838202696470914)) (.seq (.w4 283941991156748226 278630349130237746 142641810391898885 280142328054881214) (.seq (.w4 249601910727446606 141938299187826498 136031447717322606 34274476944593742) (.w4 139971934171367802 7148421292950470 256918542069075925 206818096448343010))))) (.seq (.seq (.seq (.w4 278590075200146558 137437774624786510 283097789439876666 160515033481285362) (.w4 33992374843147214 173885318131814334 143061987155542219 142786022632001494)) (.seq (.w4 197105010758196646 103937983222978274 127578750147692254 147145525992562354) (.w4 249606506339176054 141938299187826498 136031447717322606 17100899820835662))) (.seq (.seq (.w4 146301096687769674 34274476972642298 196403492211068810 15696586160836526) (.w4 272260564613275046 141801684739887238 82125631014114766 283097789403436514)) (.seq (.w4 143624494650297974 139971049421872942 86203655318572315 102529766490181498) (.seq (.w4 156295270981768602 130254433207782446 137437774765035506 30759780664545422) (.w4 141801684739887022 109942222 0 0))))))))
def a14 : List (Nat × Nat) := [(111,6085148766624010793466330289094668),(1727,42041724009310459139297625241266823274),(1278,3579503737410102186421682674709011187210747914),(1828,601661265993943692387293694463935263531039),(594,42041744207530769948209893600075587723),(777,155354568739328562194964558),(649,381666588240033972247484757175915854706356117686272046),(1235,927821245549494303),(1128,7600896307621337350150),(1979,91058851981339341688853688752963928109),(50,6110921468762250989641053266817055659294941229),(294,1282568147242205998791065591851),(838,3347194771197574873705086866959627204645279582904677384202)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64814460392246553 118048874916810634 86208929548801877 87192020719339314) (.w4 278590337225527258 256216851718013130 118010275981363578 139964697064443406)) (.seq (.w4 128705478957142482 137437774640648278 283097789439876666 30756447764418046) (.w4 141801684739887022 42434090081261006 146720109566951970 41909434162417726))) (.seq (.seq (.w4 109569166334301665 63688830996514522 280846041148491562 130819462083806995) (.w4 102108546247234730 110691922287986402 280846041222943066 206112209976726095)) (.seq (.w4 167690755394833286 140211667441747754 142926978943228750 236794618890227670) (.w4 251858220252988018 72106078045274 58480392814133262 257201752196187790)))) (.seq (.seq (.seq (.w4 80152424321978958 62560929604373690 139968330637313746 61855996648556278) (.w4 210196208640529118 137437774765035506 283097789439876666 283941991024624490)) (.seq (.w4 158826978108444606 109568778692037058 63685751518856922 130254970041995934) (.w4 156856481417862070 173885318212554690 82369040790654970 66923194888161710))) (.seq (.seq (.w4 149116014021773026 170189323689464170 82122838241149894 167553658984304734) (.w4 81737847018822642 25688811523216461 353039893863426 158401827757686786)) (.seq (.w4 34271414589132398 114634101176472018 61997979752139130 109708233103181946) (.seq (.w4 143627252066359922 154886392814968622 87194894964298038 167692988952807218) (.w4 134616346210144122 196403492310949766 137435463937755346 238237358669369282)))))) (.seq (.seq (.seq (.seq (.w4 268176085125629521 128707480513479386 169245379105984470 141935799342795962) (.w4 141801684739891054 173885318066279886 112381545328349490 285350090813312906)) (.seq (.w4 212719047220110 279154541225115650 143060702780524190 102535410193732050) (.w4 61998035645827034 262829774428774170 167692988780710318 146019501486968698))) (.seq (.seq (.w4 146582563171799098 130257031702974538 137437774765035506 283097789439876666) (.w4 141231008176869146 196403492443852530 493789242823074 13160821586334790)) (.seq (.w4 58617959712785046 99860873726461518 169244760659398626 182611244161504610) (.w4 272261217583304782 141231008132305030 196403492443852530 158826986649489714)))) (.seq (.seq (.seq (.w4 173885318014765266 156292152843897698 249606506339174110 283097789403436514) (.w4 142610617136647798 259310426536088166 214544403203598 128705478964482514)) (.seq (.w4 146578804986945126 141797561699471434 141235376123352526 156292878575406706) (.w4 249606506339174110 283097789403436514 62953198727532150 236514698625092978))) (.seq (.seq (.w4 70723717037231994 109709641926120930 143626581916453770 283097789533724462) (.w4 64814460392247106 48738712437591834 49469482743562406 274226998216295514)) (.seq (.w4 127586352331555790 272258069354185578 129973644510728326 182611390273621578) (.seq (.w4 262827970368446266 44123069018083194 127017896213417678 189927261475245558) (.w4 273806675590711674 157278955875933110 283097789439876666 134619717640195582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143910075602247558 127721695312679330 273845274526156594 76353349575707645) (.w4 284786669380636630 15975322034312278 34270856316780550 196403492326019446)) (.seq (.w4 158826565770612506 138278484405849714 86205965830523294 141938299187830374) (.w4 203260606183710574 219169658966445022 183174202741165522 116890994556862914))) (.seq (.seq (.w4 259873655711927526 189648045626957038 212843564702710 203300200395381642) (.w4 66364505566023778 15979277781239930 66922636466915406 147004784226930750)) (.seq (.w4 137437774624788566 156856730543919490 30754987495592314 143910075602243502) (.w4 173885318009262498 134615474264543066 86205965830528902 141938299187830374)))) (.seq (.seq (.seq (.w4 273347875384663918 239042630547211858 182611244321409146 146301517587482282) (.w4 141231008151965778 196403492443852530 139402047879450618 148838202804996498)) (.seq (.w4 173885318014765266 156292152843897698 249606506339174110 15975596963599842) (.w4 137434132634865602 111819329920080043 239048828121319130 148838464676759674))) (.seq (.seq (.w4 130258835562631310 284782314178779787 281269443352528038 130680695952838614) (.w4 70723716858714282 109709641926120930 15975596919032714 127862638968112562)) (.seq (.w4 143626581977800294 149115563180498734 283097789439876666 141231008176869146) (.seq (.w4 196403492443852530 79450283021766650 50039566647205479 39758342608454982) (.w4 44123068980462682 33992061262431510 69174350344788471 133354901345994822)))))) (.seq (.seq (.seq (.seq (.w4 38636303996092594 39336911854175314 70375210943310 249887079291881042) (.w4 267755401715322850 146863557193699286 143626581996015702 157700549970173742)) (.seq (.w4 141938299187827066 154886912493821806 79447001550491958 273809055096442746) (.w4 283941990921736610 267794249727020974 59047861073412693 267757970260297170))) (.seq (.seq (.w4 79454668165808770 280845968160657710 158863433739996994 155022865281523361) (.w4 211121409036282 60026331987384082 283097935584232914 275888988565865442)) (.seq (.w4 143908804175921750 129550297934958902 47922916671293038 147145530305089594) (.seq (.w4 17245080765829586 146156523755078802 275959669756072006 279160378085803601) (.w4 146016546505819806 146582563171799098 160515595994468430 114211845689744267))))) (.seq (.seq (.seq (.w4 270149416485984214 142639774698901474 157278337505103478 141938299187827070) (.w4 141801684739891054 142783488495261134 212583995495450067 21608996392207466)) (.seq (.w4 45810454041133974 267475331199833043 210198652359351438 139402971231356690) (.w4 143626581995099090 272260865491410734 134624047070777478 60169633642913670))) (.seq (.seq (.w4 173889587267438034 34978112846503498 110730117556670398 127862690554646393) (.w4 114638868458839026 72260713776718 143908851571295966 52426550613970418)) (.seq (.w4 272823978678095470 143627097404408802 283097789533724462 141801684739886914) (.seq (.w4 158826174928590286 240029132995200467 268182673685549554 353581081494862) (.w4 155305066126311430 280846131357618166 13162943166356406 40920822934081470))))))))
def a15 : List (Nat × Nat) := [(1820,585352137676315556674506107372804372570158),(452,328065602074456584802458258966145005412362),(1191,34759015660898587404247047),(580,1228185225739312460984088920236),(1297,156548666096659028604418019706466596003850),(1444,125133231182997845550776465),(1661,171521422872744862908368489890507238129693),(1128,927843787551432782),(1938,76771032805615548999614511),(122,158977804040435601829650439),(149,159587579653094931035570206),(1960,628908300632922111313317322782),(1762,42205524452126761556845970305589690397),(1268,143685708024520793994249583975300574648819429912322058),(372,9371873810690001715247),(290,2843625438882447131120504985763617745441890310)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141938298972347961 40928089961209710 273102988176070157 156296194315847390) (.w4 280846041148495706 198688638212050562 233133386828022877 268428690365029830)) (.seq (.w4 96056190074162254 70586965156760862 130256902738220558 136025825741311986) (.w4 178529758219800166 128424558037635066 134621401370792782 146301161326845830))) (.seq (.seq (.w4 283097789429256610 63688482153274294 139402971334515518 146297866967389138) (.w4 249606506339176054 141938299187826498 141801684739891054 128428264683017678)) (.seq (.w4 266457313297633698 180358357842594082 142922525273430698 61152300691951578) (.w4 249601910775416514 141797213817212866 52427757518394830 198691455744414114)))) (.seq (.seq (.seq (.w4 197109142531804549 62561157302652322 210616969287632602 210652823719579078) (.w4 118750874420057845 70581742412957749 152214008292116266 207206272451547278)) (.seq (.w4 108305423797126954 102108370028660470 130255893502428898 207273466256625650) (.w4 61716801098948049 139402760938128818 66363998628155490 64530292413633866))) (.seq (.seq (.w4 157278956009492466 148838202688868490 210618008678632958 142639774567437318) (.w4 173885318096816914 249606575057080130 12601598390799990 200902771193873502)) (.seq (.w4 257483596555028050 130819272907752350 215119138805321698 210336946156537822) (.seq (.w4 210618008736040798 198655317834009566 280846041148493910 156856713346096054) (.w4 283097789439876666 196403492443852530 158823855577173634 38321844786761498)))))) (.seq (.seq (.seq (.seq (.w4 133349970671764266 74803712562233350 61995858145251294 61858492088257982) (.w4 266631528999491554 66364153373987162 130257035981949050 137437774765035506)) (.seq (.w4 283097789439876666 196403492443852530 173885318096816914 104501246774908771) (.w4 91552594562715922 122654982588403078 94367687910034386 156291143392233186))) (.seq (.seq (.w4 280846041163437914 130678677234323590 74137447093963538 121811012849961669) (.w4 179794995466540754 97328170204859810 61715263455300214 237356052660815958)) (.seq (.w4 74100256927320354 157704926443148294 128428952015540598 173885318041767554) (.w4 141937951189830958 237392933708046190 242144009254011121 47500429189650330)))) (.seq (.seq (.seq (.w4 57491266141225174 32582586377373262 74557082480349246 189542200543352073) (.w4 28503793172678145 212585146688668450 7531008308741226 50032179258261522)) (.seq (.w4 146301551961376138 13167594624454722 8621724907275542 212585146584727718) (.w4 7670474472228222 47641089359937538 146301079516284218 50913132927451510))) (.seq (.seq (.w4 81566086946299341 128564681475035002 189507385371723174 125610362352635874) (.w4 272261479700828146 141801684739887238 99716498496493006 141937951189830958)) (.seq (.w4 142641419672821614 210620894856679118 227046190991478554 93243278384500050) (.seq (.w4 200202794564913766 74805224317847602 61856018153147302 210197857832863710) (.w4 210620894846846266 148838464676761662 130678677360021642 118717377986497298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 283097789429256610 49862683863489462 61159018038099982 96057693176661222) (.w4 74523354223154606 70582360906468538 13160353230818802 142640616477366006)) (.seq (.w4 129552120238640098 134619949793349770 128428951883161478 173885318041767554) (.w4 141937951189830958 82300221540474734 34410936721805217 82267055702611470))) (.seq (.seq (.w4 281268926913414610 109285547261658546 96061550014564102 153337851069403002) (.w4 148838202692930678 196403492443852530 52428337310142018 249606575057080130)) (.seq (.w4 125614270824517238 158827562167764950 164735018979725575 44825759890735274) (.w4 279437077138838346 122654974013281866 133351650061913234 180358439324944098)))) (.seq (.seq (.seq (.w4 154886328394387686 210055088739518422 149119939656224826 99716498496491882) (.w4 158825878575845146 249606575057080130 129972670448078454 141793421227791886)) (.seq (.w4 153377343157114318 40888494666358585 142786516377471658 210197857910853898) (.w4 134619949793349894 136028776254349190 158823855594869582 249606575057080130))) (.seq (.seq (.w4 139969494636760694 264660542772777223 157419680422499442 63722731170468979) (.w4 139404839536235230 143626508864520834 283097789533724462 136028776254345026)) (.seq (.w4 21639988857869134 17241126155518705 34414793550532918 34451494033887138) (.seq (.w4 40891565490900953 142642123847045110 141941374392407154 196403492307410798) (.w4 158826174928588570 198654931264669986 20024588289507942 127583255644675742)))))) (.seq (.seq (.seq (.seq (.w4 40746464403460930 73093916721742 94367460259990106 142780074103610518) (.w4 112240309537021522 210197857832866058 147145521715417146 148838202811551730)) (.seq (.w4 173885318041767490 137435004298399022 130260162861010882 139964091631865454) (.w4 134620087111975838 21644382593556358 218357067272227525 61721315106818678))) (.seq (.seq (.w4 153476509622144014 180361364195968722 142639774646476026 64530292406420434) (.w4 32581387948724214 198654931358650338 130677801032812834 280845633135642066)) (.seq (.w4 156716005922511798 272261475283046774 134624047070777478 136028776254349190) (.seq (.w4 52464745774650190 194571852029431765 249601910712109346 149116168684375874) (.w4 141938299187827066 141801684739891054 52427748926363086 207275983007846170))))) (.seq (.seq (.seq (.w4 62562033459073885 63685764460647550 2185882932943426 170367026776838182) (.w4 212592340663862234 47500686929887502 70383777153238 279154541225510498)) (.seq (.w4 129977394984978078 146441821388345398 147145530305613894 137432659257790018) (.w4 136024382463351734 45954623354245966 283097789439876666 141801684739883934))) (.seq (.seq (.w4 109285272314811854 127726488534714230 15697429217446947 9506268269707506) (.w4 7529973214806566 57491266141093906 59610845439002206 146301079604892114)) (.seq (.w4 146864046738706498 51439618596209946 130677032184877803 207239286775157482) (.seq (.w4 141938299187826658 141801684739891054 128428264683017678 125609808351400354) (.w4 210621075305830147 142778892921145034 82263087197258102 2026272133194))))))))
def a16 : List (Nat × Nat) := [(1656,309519770608060034874056507421),(843,77078282355939235375366290),(526,12806746651812073586651374463155784049174505311095075088785438),(529,1739629648569836909453046538227068873660932106),(1346,42374274414509742897832031876657143970),(361,444694097146442793563975830947451313931199332812674863857680602988550472985681930),(584,9408843893568204333134),(1998,2676245972490035154379762249487737235882352650),(1308,42041683419733357707544745490072608883),(372,927837190481666126),(776,589320214122147154588601557131),(1472,9298086834396774424654),(471,3870629463939093987276726644064971976579930598201717940638387168983992322528519487498)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127723189968111453 2187755525835530 139401468049563194 136027629414845474) (.w4 134624047070778190 66398903890550662 7811216417030385 262689638121248611)) (.seq (.w4 115232716354952178 140246077550694093 167128690265491562 94225782304479006) (.w4 102106931202165818 84380140904843634 60026692770008694 179933589741179346))) (.seq (.seq (.w4 99437359969669082 143630224119105818 128426791384588078 158825590780920726) (.w4 283941991055036186 196403492228238894 283097789439876666 121106886214783050)) (.seq (.w4 196542215516916342 247487734544404174 118151275460756546 140809422670990966) (.w4 84374767950172742 179933589741179346 99437359969669082 143630224119105818)))) (.seq (.seq (.seq (.w4 128426791384588078 146723373791907374 52428049584292758 141939063565128098) (.w4 141801684739891054 61715666098034126 142641514172323458 51302690725757286)) (.seq (.w4 86628144041365410 142778892921145694 32301278804118730 146722166782361662) (.w4 272265241964383862 141801684739887238 64813511190058446 283097789429254426))) (.seq (.seq (.w4 125609808325057462 158827562167764950 164596788774409986 142782019553268730) (.w4 138279519523508090 127862669112182490 129552120305617882 259455411918675034)) (.seq (.w4 12600358281352306 130257023094554998 157278955875933110 141938299187826826) (.seq (.w4 141801684739891054 64813511190058446 70583683717335818 207240798635757338) (.w4 202736420395387938 164593663141282594 142782401891337898 73960210943641890)))))) (.seq (.seq (.seq (.seq (.w4 141935795037868686 64815607146553198 136024936470350602 167161336341533518) (.w4 96057693308784505 197109206978595962 61716732363611374 137437774624789134)) (.seq (.w4 283097789439876666 196403492443852530 125609808325054018 158827562167764950) (.w4 167164286957197058 96057693308784505 94229763749514362 272260865380256810))) (.seq (.seq (.w4 134624047070777478 128428951883161478 70583683717335818 207240798635757338) (.w4 140216078353632878 60168199032865562 112523051620966322 210613666617954266)) (.seq (.w4 66787156046970942 133350168422450906 167128097512296406 148838202671304766) (.w4 196403492443852530 141937951118265922 52427749039218542 173885318014635506)))) (.seq (.seq (.seq (.w4 12599340442915234 8519061206504079 148838202679820350 283941991156748226) (.w4 208259229786865727 19217154966224957 211336029077766 167126963606978562)) (.seq (.w4 128428264692977726 207242306124320302 158823855716763930 130261184931761986) (.w4 271837178558120294 94507265767052074 95773761406568946 152216306206706734))) (.seq (.seq (.w4 22874199230844026 149115863714824854 128428951883157866 173885318014634762) (.w4 207242306137164834 158823855716763930 130261184931761986 109283645414607907)) (.seq (.w4 130258870006124410 196403492443852530 137435004298397978 207278753363464130) (.seq (.w4 25404287027053665 4296713223209634 128567975717831450 93241440124340710) (.w4 61153043675941366 61996772866330318 127017913331027930 247911248311551726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210336946128361962 81982621554382678 158826174815471410 146863415403941658) (.w4 280846041148493914 148834706574613430 134624047070777718 173922344994021254)) (.seq (.w4 130817327452721617 68189427453759094 38354880465538766 157700816173603702) (.w4 283941990905090426 69741419238989698 143627376484878034 44410294828605230))) (.seq (.seq (.w4 283097789439876666 139372847484571306 253542951195836862 155308210207923894) (.w4 16960110779367970 3588808100742306 136031434965188706 146301079510260598)) (.seq (.w4 272256729342087238 283801253416734854 196403492341354154 89722869807910446) (.w4 130257040214263538 283940608124325778 67633002613641354 143627376484878034)))) (.seq (.seq (.seq (.w4 67667164779323182 25404287027053665 160515458441741998 14010705342038806) (.w4 194996044371791706 67628720503725414 146862294338572178 134615800722690138)) (.seq (.w4 132090793818791814 102111041560712014 97464209016424182 62560551673202402) (.w4 280846041172739822 141937951118265902 228031980545711982 222721428421149670))) (.seq (.seq (.w4 110552761127474458 1903385874733206 134615800739995194 132090793818791814) (.w4 108866441001767758 143627376485402338 126595872814210862 210334338989756626)) (.seq (.w4 141937732231040834 45816698098392942 47499183784919282 70375196656774) (.seq (.w4 44411136517406822 136031434957590490 93245249795065822 146582558876698498) (.w4 12882022365986870 130258964565921522 141798326073106306 61856018153149902)))))) (.seq (.seq (.seq (.seq (.w4 128431528865239386 141937951118268990 8481498711400302 166426510497349830) (.w4 283515775526961238 99434374986792962 272256729333440302 12886119643418758)) (.seq (.w4 196403492341354154 217759544087088882 9223044991616278 211434835477830) (.w4 277182588545859586 269028361335801070 126595533432360730 81983050921085538))) (.seq (.seq (.w4 146301079588510270 148838202551767110 210340841568928110 283805784727424630) (.w4 196403492341354154 156290868514458234 249602129895297010 283516711841729691)) (.seq (.w4 166426818465865518 146582554449216658 110553661902004078 142783080504564906) (.w4 7251972970322578 147145508721329226 114637098920382554 143627376485402338)))) (.seq (.seq (.seq (.w4 30047692367011630 283798401546912870 148838202551763310 67628514504282050) (.w4 173885197795528622 283941991076007870 45814404342058818 143066123171987694)) (.seq (.w4 38358651447345950 118295380264947678 160514543770475154 156715649318978510) (.w4 210338591026778250 61856018179493494 104077277515025462 143627376485664490))) (.seq (.seq (.w4 9359191384465198 41165730429731942 272256729217441666 136031421954330758) (.w4 132085596844132226 134621401370792782 142883957445304198 130819410315779618)) (.seq (.w4 100135901969715810 136023003806108438 130256009495512962 157560422280794470) (.seq (.w4 116462142129507574 143627376485926642 39625220224524078 12886141024403470) (.w4 272256729388355518 134624047070777478 113545275285774214 0))))))))
def a17 : List (Nat × Nat) := [(1496,718702280749144371573221103249869515096074),(15,408386032077578785154791168454917072617498),(1479,42041744207530467716754989942781911179),(1235,113259429388366),(1128,273618595719157237648493837711367270703169),(480,401127332223761971568231817233),(292,1302356446900828619958726565900),(806,7600846764177145577532)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60028505341235161 271415783348306518 155026597721604826 130819410315776306) (.w4 38633632665502158 128423995571372870 157560422271881302 116743634286611642)) (.seq (.w4 143627376484878034 26536633807478574 41165730413216598 196403492191412098) (.w4 141938299187822646 132090798043373422 228244485761733454 142641810461758641))) (.seq (.seq (.w4 272824992088920026 157419427094794706 61998185899038554 62137501728835294) (.w4 137438728119980378 228209301389646774 493790278520342 148838202551764114)) (.seq (.w4 12886141249720258 196403492341354154 232674750030352114 115902245909497750) (.w4 271412742454842738 130819410315775966 148975413906179158 61997146542379386)))) (.seq (.seq (.seq (.w4 61293051040696030 104077251744434074 143627376485664490 41165730413223726) (.w4 196403492191412098 134619949793345590 113511100230999942 228210147433845582)) (.seq (.w4 249602129829629462 16299003736034934 129831894478295001 266631537566221894) (.w4 34978164446401306 141232232095747658 147145525992036694 130258964497240202))) (.seq (.seq (.w4 61856018137679950 156290877104655246 494331669975026 141793412771808402) (.w4 148838202551768526 283941991156748226 113511100238335658 206994967558691766)) (.seq (.w4 277470424372281597 140808958783718154 1904150389919798 283097789439876666) (.w4 141798326073098606 4864108570154446 160757545348694282 110553250769473134))))) (.seq (.seq (.seq (.seq (.w4 142782535019074738 160519431427262110 142927202273791198 39058645310178098) (.w4 136024846259651658 147003770608621306 157560422281187414 108864422430971734)) (.seq (.w4 116743634286611642 143627376484878034 39625220224524078 283798401546913422) (.w4 1905949851713902 283097789439876666 173885197954256626 60166704518433947))) (.seq (.seq (.w4 28359777696187670 173603366363926150 39621303282240430 12886141024403470) (.w4 173885197943373878 78043157219708190 156290868514461150 148833817649942514)) (.seq (.w4 110831710661708046 141940171570352098 139408099468451694 113505761594246038) (.w4 283941991076007870 242568691356963655 188378685104265778 70392366829530)))) (.seq (.seq (.seq (.w4 3448195169720998 44268256095310290 257343795432719638 130258964437999482) (.w4 494103817292410 1900349346612370 127161627284151866 62000874499936090)) (.seq (.w4 280846041172739806 141232558636731974 32585094491734890 137438796837885782) (.w4 140245892970912694 196403492285121422 110233616197553906 128709035178004078))) (.seq (.seq (.w4 70869659858049154 110833261043191578 143063967042702622 128564689926161302) (.w4 110409815893150874 283799032964385402 146725246339977562 249606506339176054)) (.seq (.w4 148838202551766850 132082526074638274 134621401370792782 129971711784361862) (.seq (.w4 110835043674824602 275777962703917634 146722725074242218 137437774637239926) (.w4 3448070627986930 252135129690346210 26529800478852702 141793412545839118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148838202551768526 283941991156748226 155027070196846250 136031353366974454) (.w4 140247829947124483 142638005040775858 2182829216960038 32305681032484750)) (.seq (.w4 252137698029014906 137437774639730242 39617888594628082 3588812413404766) (.w4 26529800530629346 141793412545839118 148838202551768526 283941991156748226))) (.seq (.seq (.w4 155027070196846250 136024940978049014 271979415044202370 27937252688727954) (.w4 275215489350174450 129692853350110490 141938565368844662 64956344634908526)) (.seq (.w4 247037876444667778 160518434935737314 142645285074833370 130257663056748174) (.w4 212401291857730 154882415560294502 71642405736758 143768066829910114)))) (.seq (.seq (.seq (.w4 125612673112284974 28785178029793154 141231008050906198 41165730413217754) (.w4 141938299187822646 173885197701816174 196403492443852530 117871029033410191)) (.seq (.w4 61715263499081186 105207073000197134 284504799245437914 139408919798161122) (.w4 29485682900803214 146720989963027306 143626581996015702 136026615881735094))) (.seq (.seq (.w4 41165730413216598 71981523730914 141793412665901154 283801532721731022) (.w4 148838202551770926 283941991156748226 19881329686941354 29492941292277294)) (.seq (.w4 210615221290733122 56512679545210526 146300985022415774 147145526010515526) (.seq (.w4 30052184787325018 41165730429731942 71981523730914 141793412665901154) (.w4 283801532721731022 148838202551770926 283941991156748226 114180764054523562)))))) (.seq (.seq (.seq (.seq (.w4 160512937405779014 28785178160729310 38633632528797246 39622411334521206) (.w4 41165730401026778 1905949851713902 283097789439876666 173885197954256626)) (.seq (.w4 283801532721991986 32307668528242478 19918321040556906 125612685996659670) (.w4 71002267652406 141793412665901154 283801532721731022 148838202551770926))) (.seq (.seq (.w4 283941991156748226 99119829870907050 30753840724117462 38640457231173830) (.w4 143626573534660954 170081359904179678 85360471500853550 25687638964636126)) (.seq (.w4 12878736462906098 272256729388355518 132090798043369606 143768075405693774) (.w4 139965938409479982 103655035035653078 206113223587466426 249605411054622454)))) (.seq (.seq (.seq (.w4 137434132634865602 61155598102667138 142785610123775958 266490022750919394) (.w4 82123036746780290 116747199182080790 61996738480508318 206116363247618946)) (.seq (.w4 49892223681628122 41165730401027410 1904150360821366 283097789439876666) (.w4 141798326073098606 154890271156934094 280850318948503862 106755695526383386))) (.seq (.seq (.w4 248054189305830762 134619949793349590 264800700603899782 81139137292734402) (.w4 142786842759597946 132082817999110826 136028776254346062 249602129861873202)) (.seq (.w4 21008329205026802 70383825788846 106754446539685998 81143243112914826) (.seq (.w4 22451883690758026 244957500481798826 137437774637239926 283097789439876666) (.w4 196403492443852530 283801532739554986 51693319189503790 3258845695594))))))))
def a18 : List (Nat × Nat) := [(1470,871548174630695641212449431569),(2016,113258959626318),(141,91277957943850287122137102),(1269,83751424436081803092351416407867916335),(1740,927804750391918622),(758,33252864450672014185888126379528026704908701237260)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 218784609738623961 56929609020675938 70375187088546 165859235256795246) (.w4 146441821294888170 12885788800520266 58339642484624347 47500515134611374)) (.seq (.w4 147145530305089594 96062047113941458 145177236981226814 3312435664061074) (.w4 70474023768610 81982844832515390 34270701680003030 137437774624788946))) (.seq (.seq (.w4 141938299187822646 173885197701816174 283941991076007870 143768066867138034) (.w4 128708584448401282 163364937412451122 3449801639790149 284048541652553806)) (.seq (.w4 208929055723686146 280846041146262162 137438796837886902 173885197872730046) (.w4 133316063085928322 260439650747351210 215543425558447798 6686411582277190)))) (.seq (.seq (.seq (.w4 32583204641243150 106898366728832282 146160337818422726 249601910727446606) (.w4 148838202551766850 132082526074638274 134621401370792782 143768071162109830)) (.seq (.w4 244957749829902210 81175330823278194 117590533168106893 143063649142119082) (.w4 50321041828025030 778353344972370 4152788846182406 165862387762659430))) (.seq (.seq (.w4 130678191839839466 137437774624789026 283097789439876666 196403492443852530) (.w4 143767177775222442 244957526491602818 61721464408215154 159811783962992126)) (.seq (.w4 32305681116628250 106890640214269598 496934158667206 41168973226115170) (.seq (.w4 22448666659853026 146300589994741642 137437774624788554 141938299187822646) (.w4 173885197701816174 283941991076007870 283801532721729010 163368515125714734)))))) (.seq (.seq (.seq (.seq (.w4 108726609739978009 264664025947512478 155027065876581998 235282438339495150) (.w4 103797211404375777 122515713849886418 130255807719607686 45811918668601887)) (.seq (.w4 494103816507350 141793412529849490 148838202551768526 283941991156748226) (.w4 235208883711708842 242142471561612722 33989170868723274 137437774624788362))) (.seq (.seq (.w4 47928590295437082 20759297114308622 41735342020038626 12884225433862146) (.w4 125612673112277046 283801532842053362 173885197712170798 163330212663594942)) (.seq (.w4 283097789439876666 128142275593012167 206075660956667986 61435081306608862) (.w4 103832820917012186 206815622582572253 103801325912923490 117593561053465566)))) (.seq (.seq (.seq (.w4 137437774624788098 47928590295437082 210477279707987982 3448070651058250) (.w4 146718889604487306 283941991010078782 24004312636133366 196403492341354154)) (.seq (.w4 148838202702106586 243441707980885954 179794995469156413 211692504288842) (.w4 218782848905183334 26529809107584162 7817418296070454 16963345107849278))) (.seq (.seq (.w4 143770089604317186 70583748210007854 33990605520572186 141237764230942530) (.w4 244961026777875406 23996998042977886 141793412659613658 148838202551768526)) (.seq (.w4 283941991156748226 104462640338112170 130257010189342050 172055533073110939) (.seq (.w4 197109142516733850 109847888238283690 61715280635168926 94367374364968682) (.w4 7813801877375606 34273888479943678 33990085791912402 41735342020038626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3448083497158238 142778914434253970 136030258005873186 249601910727053374) (.w4 272256729344184130 12886119643418758 196403492341354154 143767177877720818)) (.seq (.w4 122058739197353858 112526951434882270 130817357425741706 182467208099598298) (.w4 118153843992626414 10767815992351670 50319967985934270 141234800474914838))) (.seq (.seq (.w4 196403492306093954 3448070636506946 173885197822661226 148838202814435058) (.w4 143768071230132162 189469200095846274 96062021476650110 189507385554046842)) (.seq (.w4 212401397632630 146720105271984230 160519830812299326 4151779575666426) (.w4 136024846358745398 26110998308392894 142642506070294530 283941991055036074)))) (.seq (.seq (.seq (.w4 283097789439876666 280850318948503858 171180696553328226 164452363137909654) (.w4 139964117249098754 50314861313073086 16959500878808542 3870283077976078)) (.seq (.w4 142642506070294646 148838202551767114 154745595175174510 280850318948503862) (.w4 136024846358744350 196403492341354154 141937951306354418 285947367190634350))) (.seq (.seq (.w4 19916117716440101 16959501057072798 492583393625426 170082511217819746) (.w4 146156566736736834 125608601483284542 280846045466530094 268035618316522051)) (.seq (.w4 214698992103790606 142783578679090526 276620102460182122 211447698227746) (.seq (.w4 3448177986830338 32299960258069650 249601910727052842 154745595175174510) (.w4 164456026749734902 136026976593972838 148838202551771010 173885197953470402)))))) (.seq (.seq (.seq (.seq (.w4 283941991076007870 110834738732113591 142786894364744634 72170729704486) (.w4 281826925658705506 147145530327237778 143768066683506674 81983562069253934)) (.seq (.w4 96062022523356134 1903914058321802 276623787666120250 67628673418731454) (.w4 283941991055036074 249606575057080130 284680905839546302 263393703525685813))) (.seq (.seq (.w4 127860740595717042 276623787616968602 285912165559373706 1904743066308214) (.w4 283097789439876666 136024846358749058 196403492341354154 285947586265943794)) (.seq (.w4 23999180089790929 197529319204787602 272256729342090934 280846045334147206) (.w4 206821944791076126 103936527190264898 141238794856765154 173885197816498050)))) (.seq (.seq (.seq (.w4 283941991076007870 249601910854717250 222544524201103298 142785331113299562) (.w4 266492372031964342 3593704363327494 45815114122199138 146299988680049902)) (.seq (.w4 272261458103308362 280846045439135878 206818259841649950 206113227882695730) (.w4 67628673420691426 141798326073102106 137438822600873422 141941374252162946))) (.seq (.seq (.w4 34837979857526638 116745098943070846 103655052164009146 71008353047481226) (.w4 141941374252163006 67628673418731374 141798326073102106 137438822600873422)) (.seq (.w4 281828248664580031 34837547055781726 1904433732715134 155027065751936570) (.seq (.w4 225497327099908086 268036421495491986 130818929484041394 251854633954905706) (.w4 8522497412761158 142778467588703838 146860825572737038 196055126))))))))
def a19 : List (Nat × Nat) := [(758,18635885490642997538861573266055924410242824224775),(335,10425787448506785054349562762084382),(1188,5753935289775396586570345737576509602414051336),(184,93695994064039328323256342),(737,154449682434790230672875666),(1510,5285910940425604840077952548449126038061072499),(966,113257415819294),(1346,42374274414509742307441639878261334178),(2031,139102046281806),(159,2243799473692583661010518314420969185958727165471021572113),(1495,1293674339880026901888208016105803367927791973235081091964831252159861281317865613981532629194609699185573895)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156718810529470301 139963662081654838 146720105271984766 20760392409616446) (.w4 45951784388722690 210059272111460654 285912573681664366 283801296482404226)) (.seq (.w4 196403492341354154 141938299198705394 34551836280594286 136027513546149794) (.w4 32585833122956006 154749593805980954 283803555768766454 134621401370788206))) (.seq (.seq (.w4 272261977778495366 26150627920908422 160512177119102581 85781412584824450) (.w4 285349477692410710 23996461301436378 22451900869182098 20760392347097162)) (.seq (.w4 32585833122956450 67633088514032922 210055088823537434 132082526075293170) (.w4 134621401370792782 137434699560460166 146723296461393858 280845633142329426)))) (.seq (.seq (.seq (.w4 78327663480774510 157562848865618146 86768546515849358 129973542462984131) (.w4 30896128726863786 251857412706206942 40182285945213778 278873104850159246)) (.seq (.w4 147004784226928286 155171552998395990 35115435835203374 103374834609787346) (.w4 152212182999046006 239753503478059362 129127983648150310 155171651652750966))) (.seq (.seq (.w4 235703954887482294 142074496698228469 272261982145676406 283097840977514562) (.w4 46944523118252022 198900411178097590 111117072611482474 103378233094118466)) (.seq (.w4 126037144721493970 160515003415727734 65517001023229462 119137442918108346) (.seq (.w4 102247703050651362 102388427654761526 141936404911032026 61434308186015938) (.w4 143767727514650318 137473912590766394 233703109946312061 129271727546107590)))))) (.seq (.seq (.seq (.seq (.w4 229619996336262858 111539237819979098 146442006172863574 116742818448740426) (.w4 130259862044875138 80011652500593023 161219837411530402 156997296257832282)) (.seq (.w4 80152394183806510 127334649999461922 59744260009828085 142356332425845582) (.w4 92537731248623502 127302575292746314 1766870220081918 147145521715285878))) (.seq (.seq (.w4 2745813512691566 61998361950880742 102388612366010078 41593461931706074) (.w4 141940304907280082 61434308186015938 62418985300985550 155167468354605402)) (.seq (.w4 92292583242800054 29344099235201873 141089544849261418 152496088919379694) (.w4 230079248552759382 11329537661010205 59181623535014850 142364480003178498)))) (.seq (.seq (.seq (.w4 198514172374483298 158124145379053510 156575100942489062 162347700142938506) (.w4 129133193404290506 146723300660022138 130115783113773138 277604779576462870)) (.seq (.w4 121247904020628454 111960170337602582 102247672986012986 102388427654761526) (.w4 62279514782893786 181342901712520934 78887693825674918 61293051005044966))) (.seq (.seq (.w4 155167468354605402 137473981339343798 140107796833049469 32162766119964586) (.w4 251572201267463022 40182286106827766 142498526138138626 146439764095078210)) (.seq (.w4 283097432956014666 94369384385152310 78463037453962554 61293051027196134) (.seq (.w4 156290859924261726 249602670933512178 81001980542820142 172478097814654258) (.w4 214555243772972918 174029590429634134 278871335360988750 146723300656613022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 280846041148493910 249599368114282350 152176741981946854 99014142612410606) (.w4 211708562071292310 5559442329764178 204954034523275586 282957760602246790)) (.seq (.w4 165999886870578834 146160187541487826 283097840962179158 155171552737297718) (.w4 160512177296056110 222299206356799102 92297247437555362 254242652829588297))) (.seq (.seq (.w4 146019488554485290 283097944056860730 124345128482868814 45108068186656378) (.w4 92261934094681178 196265434878644086 214559564694100638 138138176391548502)) (.seq (.w4 130257023112647714 160512177107312494 119137163747854670 116744866942093026) (.w4 62561170147968722 61574534593971950 156290877104655246 249602670933512178)))) (.seq (.seq (.seq (.w4 141971335942053678 128567984163325009 93239284054690274 138704008248101630) (.w4 94368418116734854 143627376485402338 81987022725422894 32162761793673790)) (.seq (.w4 94372172020518470 143627376485402338 243726687640821550 134056454137125457) (.w4 12462501731995382 146303532023746210 263784473728585802 197532072366639386))) (.seq (.seq (.w4 144052256163824374 166005509072552146 39197123526852930 58054216149172322) (.w4 146723300660027126 46939927495774290 160512177322131534 156290868514458810)) (.seq (.w4 148832288499372018 143767676050151254 78504904969883962 93245249818270557) (.seq (.w4 181061800361530794 250730524927922106 143486243925852210 110553959371313030) (.w4 60170157696815358 78465141985707682 236939870365090974 157419689137084250)))))) (.seq (.seq (.seq (.seq (.w4 157278689598837098 147145375688626534 126879744282529398 62701667319611470) (.w4 61856018172021370 61293051040697558 156290885694852334 249602670933512178)) (.seq (.w4 127861199082725166 126175150680774450 59322047703487062 774058337829126) (.w4 10907505397399558 134897237095547798 35117935648772150 90570098231448018))) (.seq (.seq (.w4 59747442730147362 115620745215413894 116462142129507574 277291565879592690) (.w4 127864051893863646 277604779727330530 143627376486189910 236935828834819642)) (.seq (.w4 208968556587323382 133634533781079985 254249834123297534 128283914157526606) (.seq (.w4 245801839555448814 12455630777683670 55808790242594330 70474007381250) (.w4 139825089232969462 146441817093246886 283097944056860746 35122475170202934))))) (.seq (.seq (.seq (.w4 69737338983092690 148975443992053458 236936370008690830 61574534562387286) (.w4 156715980178918934 156290885694852334 280846393348394994 175433334866284150)) (.seq (.w4 244079043401285970 76776558398473490 10062887307514746 134197436556317282) (.w4 251568606210360210 49470960176798710 278873104850159250 147004784226928286))) (.seq (.seq (.w4 2745813512687702 35122574096408274 32198242642760146 38498199401074529) (.w4 126878777931006238 12455639357233047 633664447649686 58054216149173338)) (.seq (.w4 114212464088260342 254529775796292002 32162070409052918 210198669615107194) (.seq (.w4 156715993055695230 147145530305482818 46939824400698998 160512177322131534) (.w4 69737313175932090 32197057035306706 0 0))))))))
def a20 : List (Nat × Nat) := [(1773,13825368142),(1179,88063261480198753926190690355969638406),(655,83746353811397063142561589159407804481),(1008,42207877436972170016182177204686823455),(821,289610984576015827324563526809351019568854086271787073),(1484,203557950857670119064382740929681897376141584040992799),(1509,1961808328312451847194879149301457359312474743225823903750),(228,1873883331515001736725291843295370031583420855487369406816289818722308)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 68470692961125265 143627376485140186 68512543208706038 181766810595957949) (.w4 245801964205707782 40181929514439506 146160337945296898 280846041163829314)) (.seq (.w4 35121620512869910 11896383070867922 142074866132257646 223390533974163810) (.w4 162344685252842870 142078521107745646 143626483086197082 160515076430176046))) (.seq (.seq (.w4 142042453060291418 59744900038074194 143771983803516574 162384448029659450) (.w4 283097802211794109 130397099148222295 146019102209941334 55630051990245434)) (.seq (.w4 27522500730356138 48911253044532030 196261986024228054 172480803736846482) (.w4 26392219898937630 357154461778242 49470930111889426 58899835062519042)))) (.seq (.seq (.seq (.w4 58054216149042834 140670261530926838 104079704177054754 102249348067953502) (.w4 61715289268227054 62137493099185906 61855996648556246 146582563171537242)) (.seq (.w4 147145530305613898 283097840962179162 46939824398471158 280846393473040462) (.w4 141973839821347766 272687329755596333 163048359708263182 12456760229953682))) (.seq (.seq (.w4 146582550271427798 283097952646926414 155171552737299990 49470603730427694) (.w4 46944462844266034 163080636362723394 193726847090498377 146160337807016718)) (.seq (.w4 283097952646926414 177400577009156879 136730384968516286 192182394090362966) (.seq (.w4 70020433175710974 214702337840711582 146019196708391046 143626581996015694) (.w4 157700992260705814 157419427094794598 133912486826021246 155171552737301638)))))) (.seq (.seq (.seq (.seq (.w4 27518381715431214 278871335365576242 163048578726826050 58898649638702898) (.w4 14849611055825218 46937724095496206 137293906120999910 160519744923701382)) (.seq (.w4 59078892444126766 59039739294581021 277604779650912050 11333699548680506) (.w4 46937724095627282 147145942518406070 62278796447289426 136447806097393886))) (.seq (.seq (.w4 146159796717947438 157560430863126650 126315806630285114 83533336718642695) (.w4 154327273890711258 38777346426736198 10066585387336774 126878777913839222)) (.seq (.w4 148975414008549498 184862777879760698 280846393473040462 263499618472369078) (.seq (.w4 172587388585051930 251572467471816922 137574900169772842 126315772018491738) (.w4 126593596389001982 133913522028221038 633664447648902 72174814430798))))) (.seq (.seq (.seq (.w4 146441817216976498 130257035998072906 155171552737297718 160512177296056110) (.w4 148834083814838398 278910849286344506 119417934357401397 176133020597292374)) (.seq (.w4 67065581683284054 68611662427786494 61996764301432562 214699125269663422) (.w4 11899149134272674 147144920294293850 130116195427356278 148693689787944470))) (.seq (.seq (.w4 157278925830033630 137290689200198010 277613335235334278 130824066265977146) (.w4 59747266487848782 160519616002985798 119420931094712258 77059798766130294)) (.seq (.w4 96197301105397362 26952081768220815 5278864855991382 3870283077714226) (.seq (.w4 43840434147623010 136727442819059346 146158817490963662 46939824399519350) (.w4 137857268286947406 155171552736382790 137153224458051374 23151408326352750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 5142829303434898 77339426830620574 113792162967784190 126175124742539694) (.w4 8521608158711838 9218423654122222 492604831891590 11188980374372358)) (.seq (.w4 6972147143213366 146015198079553246 130257040293171282 277604779576462962) (.w4 160512177325150522 148834083823096182 240348644332998458 240313429721945633))) (.seq (.seq (.w4 283097643410722934 199358819671183182 29915351536569926 7389029533941766) (.w4 137711986914299702 59604149588135758 148552604664401542 2745452749459574)) (.seq (.w4 283097948333212982 280849275282071250 74386313538408914 56757807224528234) (.w4 30900273442127874 74419845409998494 130256743919588273 234786387880513338)))) (.seq (.seq (.seq (.w4 199354731840476094 133917374584786578 49474769969680430 60166696014774274) (.w4 137853441559168214 155171552766658626 148552943856590638 283097643410984766)) (.seq (.w4 122373794250067498 111115178534048034 185670863982104694 43846537469035818) (.w4 156433723485000842 83392590484016630 61715937766607222 130257255167493842))) (.seq (.seq (.w4 280846393473044470 148271473174842926 137293966259458174 127587172648554630) (.w4 186657804564237066 154461706432087262 157698483933087670 137153224458047866)) (.seq (.w4 183418252462858094 69455825342106850 126171289430722450 8519855885586434) (.seq (.w4 275071539110937562 45950792095957010 56789326804090926 95498071817785134) (.w4 59607035869858470 137010979397766990 277608670853533742 156716091955417402)))))) (.seq (.seq (.seq (.seq (.w4 283097643410984766 43846133694763055 189223715732001578 143770287297202954) (.w4 41592465580297774 280846393473040434 283097643410984766 131239045803313819)) (.seq (.w4 137007960122523758 59610003641796190 277604749617466926 148834083937915194) (.w4 234790553998790458 148834083798582494 158372026262163258 186831595092512366))) (.seq (.seq (.w4 234824345621825330 160515003275741274 157278925821513850 283097643418980490) (.w4 185707082434646019 64811913516616034 160515003269452494 157278925821513850)) (.seq (.w4 283097643418980490 186836706052838591 70486911029250 30329837126615062) (.seq (.w4 16537589064598358 137859407275557838 147143958335525646 277604749617467482) (.w4 148834083937915194 160901049034936122 128707467622941542 156012271242514942))))) (.seq (.seq (.seq (.w4 94087978184150522 147286272089065842 155171552868634610 156716091812814638) (.w4 95534209675628682 156013272047357661 137857281260979522 74380267282964254)) (.seq (.w4 147286272089064398 157419680500879350 155171552736380062 137153224458051374) (.w4 129411428891205486 263672979486999726 3448177986437126 246083503487128762))) (.seq (.seq (.w4 60170621486829162 157419680472567430 148834083715092862 155171552998395706) (.w4 189228718336089902 254244156083341686 74292233314138 130257890815844126)) (.seq (.w4 156716091813858862 155171552736383114 66643742792032046 129975981918849802) (.seq (.w4 111679837828614418 137151128529994378 95492260703444846 131207436023828266) (.w4 231578522 0 0 0))))))))
def a21 : List (Nat × Nat) := [(1153,72845381591130628609171521),(2005,931005870322696227196921978935),(195,511841842940774126787774388915781767716895),(1872,329430719794077256197038415743075384172560),(226,45197058246014025784283793721678479372),(333,628946385338451729631723135007),(1260,348491185471347563743109709461723737636960),(528,76771401749504773006565435),(249,5132046369719696086314846086127712),(682,5132048865548083819997490050343075),(1096,2832450561799879442024872111152159311759269946),(1035,345766931334896556631688765604602843766816),(678,5999246214536095031117288245482384058971693088),(1143,23204025972012373247746999544108894397854659117070),(1766,66469432121153934581878276488596185104)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143767186205645721 137157253154021074 129413889989123950 124769180154400362) (.w4 56929609206665038 46513849551224838 43846537323023970 157419680500878994)) (.seq (.w4 280846393473040434 283097643410984766 126035590007655435 248617684509068298) (.w4 111678686746971758 61433947393821710 280846393348393626 137153224471810514))) (.seq (.seq (.w4 95530017787027310 116184536929211485 61716612220389942 230601310368109774) (.w4 280001434849478602 38355138163968674 230602461361673714 72270656712545946)) (.seq (.w4 148270876158791742 39622149340860546 137011872665108494 137853428680950734) (.w4 56933212484213742 43840700436119558 277604749590200394 137297990730322234)))) (.seq (.seq (.seq (.w4 136594371903295622 162765067959699463 137854575366965874 34270701676076014) (.w4 160515492912107082 148975414008680574 31877150634346066 1763223663871198)) (.seq (.w4 249602671058161450 137153224458051374 217654697262817134 189087968916344014) (.w4 169521635592046322 192602463548675250 146301075270472210 130116195427356278))) (.seq (.seq (.w4 148975431196020958 136585786282676602 137297990642376402 137861009298493574) (.w4 115337130291466054 39058825698806434 227503135824088886 188945251529854570)) (.seq (.w4 61434681874648242 60169483320627422 275075413218100898 19212078094156822) (.seq (.w4 70375187088566 31877146342522990 131241871864562910 95494287908080034) (.w4 143767791920807986 148271842513718862 157275575734440066 148834083715092858)))))) (.seq (.seq (.seq (.seq (.w4 155171552998395706 282499772275170230 137711784850693218 57213605095473162) (.w4 95638800749364834 93805704410631750 137010979373651082 164033749654112322)) (.seq (.w4 146018457839930546 152071754699317038 137294052151332990 137152769239355526) (.w4 25411737822404462 57213605095214922 167549799040226002 151790022024564558))) (.seq (.seq (.w4 283097643410984766 151789029930602715 71850411375527806 148833869117594378) (.w4 133920359624544614 95918260222265354 137859072209783562 112100912088286182)) (.seq (.w4 108721610334996262 70304425069054874 162768581261593522 102671161096080694) (.w4 132791577768036050 12877886187048670 130257010213585286 249602670933512178)))) (.seq (.seq (.seq (.w4 135042260938596142 137293966259455286 127024222695133318 213295558949834798) (.w4 633329440195310 13586001667098250 136871414568522910 128707480501291074)) (.seq (.w4 162061797112876854 62560427136718082 87188851930236790 145737545523596798) (.w4 157700897776537406 148412214936407806 249602671063273078 137326036783795758))) (.seq (.seq (.w4 34270083101694305 132370456149954210 13725901704203926 228667110425952630) (.w4 160512151322304285 50033708303163167 130957218786903106 28367157453723882)) (.seq (.w4 128849184358600370 132403690623796438 93528421285692481 224408427067018978) (.seq (.w4 117871578803802166 75231190693482211 177822987039477318 137997426047131242) (.w4 169097584880586466 39621530751534450 500975769683214 4151874018148374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2603688634548322 283097914068242098 94366700117892818 210335773566111358) (.w4 64247477551175322 210198854200528434 254528921094524550 62418985300988266)) (.seq (.w4 61856018172022390 155167468354605402 272258000636944174 228668132658843782) (.w4 242844071765413593 4155898403162394 2604062467759902 135323095941578802))) (.seq (.seq (.w4 277606025116588386 149115915256926674 117872188679068238 86768563573692250) (.w4 169522297091857146 62561170236972098 61998361992693486 143767727514650334)) (.seq (.w4 117906801828499770 134757354163602497 141370925373521934 2607575838168250) (.w4 280322463183478482 24707823774532297 126175442572346214 105625677805197606)))) (.seq (.seq (.seq (.w4 134760219085708530 280282584279613818 143200448129467174 139548158352887582) (.w4 86768653858966806 26675966871408178 272264438855703290 156858345501563470)) (.seq (.w4 146864046738444422 277613335228911706 72551607768256114 61998361931221626) (.w4 62418985300985566 143767727496958298 254567502902399290 192606414740591901))) (.seq (.seq (.w4 13302920441564162 130256421924176238 61293051193528306 104077260334631958) (.w4 131945731160475370 198937654966329198 120687191685926046 108162650495719106)) (.seq (.w4 75649627887573654 72554073067032082 71144761129109882 130536539517552454) (.seq (.w4 131941440644257578 102391786443709482 61435034018186970 61856018166646478) (.w4 62137501728837082 272260646342168922 143631246325651270 249602671058161654)))))) (.seq (.seq (.seq (.seq (.w4 211691520368430 277324206502511122 170929929596371602 211321300978699350) (.w4 108161576786268530 65517001023229486 43839807273897274 277613004517998634)) (.seq (.w4 105768326576537966 209633752570469014 102247664395815774 62279514782631634) (.w4 108861879740991206 137294189509412578 249602670933512178 254528083576299310))) (.seq (.seq (.w4 3838398435106670 23159780076226074 170788805571973922 151646638893503586) (.w4 129411404228530962 83816482303185074 131942733473972298 170648308484087354)) (.seq (.w4 196266169249893310 61716513427755814 61293051027195606 124765671122865174) (.w4 62137501728837574 143767727496958298 135890615846768954 130261184843291714)))) (.seq (.seq (.seq (.w4 219060492807607027 130116397340363770 102247672986012858 196860369382606546) (.w4 194716652451337581 143626581995884778 61856018178187054 61435034174819966)) (.seq (.w4 634531133490894 277324206502904898 211320729771901586 28505348085059938) (.w4 134479877842210506 2604981428882366 172479781547609766 209637098420770602))) (.seq (.seq (.w4 277608670905437658 119137606162910798 61435034018449122 61574534593971918) (.w4 156290877104655246 155167468354604862 160516059975588790 283094890435383062)) (.seq (.w4 134482648149298651 39625323341349954 493446684673430 3874496440369174) (.seq (.w4 3028503850319990 103231027187092642 130115740290715302 129692754574641166) (.w4 277604749508543646 272265242063081786 50354907546684579 0))))))))
def a22 : List (Nat × Nat) := [(1766,990471721578474690907181015055),(975,628946385338451738979652755521),(1808,5152358509832784285761219062554689),(91,35352925692728274790565291010700035543815978229793),(1383,64306597221903853144013692921831817331),(886,5152358509832784168651683751788609),(808,1015322941131492691741346691282901785308208528377711827133695273626484907505459232),(357,4795240097721921828466047644614389735449772078)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 87188852027360661 111116591545650338 211322164368313962 208648122046159518) (.w4 149538157805113526 127723245813698722 119136803004025210 61435476400080610)) (.seq (.w4 62418985300985550 156290859924261726 181344989081178098 135886999513403198) (.w4 46522379271871554 149573664392285658 61435034142183777 102814775181018830))) (.seq (.seq (.w4 110975480346646006 131942102113356651 223989818143214442 156152995842950514) (.w4 46374782708944494 58484820971552874 40181787728609290 149538157785453394)) (.seq (.w4 147145530305089590 61293051195625078 61856018172022134 156290885694852150) (.w4 155167468354604862 254528702056963886 249601743130005094 49756041991000530)))) (.seq (.seq (.seq (.w4 40468064479022758 110974728808239618 61440553115127382 61856018172020430) (.w4 155167468354605402 219026104028962606 131944545899449966 156573692093728862)) (.seq (.w4 129411507378000678 277608572128137394 106471068996013682 61435034018449122) (.w4 61574534593971918 143767727496958298 135886999513403706 129698234889870402))) (.seq (.seq (.w4 160518722709947690 99433176757866851 106047898837390702 130257036021798714) (.w4 62701667322630130 61856018164418638 102388393293974362 135886028646581978)) (.seq (.w4 106084831210315630 105908346581356269 156290413453839302 155167468354604862) (.seq (.w4 129697363118989102 160518722709947690 198937397355057506 214560243299979494) (.w4 71595119414870 253966684109741706 134478696736556850 106050260890747270)))))) (.seq (.seq (.seq (.seq (.w4 85361184491639138 61856018142136398 156290885694852150 155167468354604862) (.w4 160516059975588790 283094890435383062 57069963280747994 16541695053334150)) (.seq (.w4 141093582066228486 64817363871143274 13725970424072622 130257040293167490) (.w4 74804189235453650 137294189509412578 280846393348394994 46943719941411334))) (.seq (.seq (.w4 249601743130009454 39202894901252562 128566648402677646 193022511215877770) (.w4 143626581995884458 160518722857410350 130535908145433974 61293051027200386)) (.seq (.w4 224269025476119927 126734522841242674 64248877608799862 61997146456655846) (.w4 62137501728835294 46940099306918406 156574250531490914 61716513393155950)))) (.seq (.seq (.seq (.w4 61435034197886678 143767534241121998 280846041259643194 131942102113354115) (.w4 156152549083126834 3872061225632942 58484820964738498 49891441769644046)) (.seq (.w4 190348851058509186 13585271469048182 147145530305482818 130115705801215606) (.w4 135886999373418302 46522379271871554 41592706063995346 43566823397727954))) (.seq (.seq (.w4 13623969239080506 283097484380151493 277185144284946119 141090910637198862) (.w4 58336734787080534 42432634107789422 211121319386762 49470741179334658)) (.seq (.w4 134474719692915990 147145530305482818 74804580079701622 162344676457645794) (.seq (.w4 46522379271868182 172478570234450386 254525626796280670 156290851334064986) (.w4 41592310957018942 43566823397727954 111577261134388794 50040077703251521))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133213459446039802 13585043938150490 135886999505405142 124765203034473782) (.w4 124345915470846902 13624991562142050 277894677102919773 75226500491054758)) (.seq (.w4 280846393473043994 3274460781547210 200066820369617762 253964824281813870) (.w4 155730336735627370 1057311458529622 275072939264902438 70379481794174))) (.seq (.seq (.w4 174023130602210426 147145530305089590 277609083353632374 129693493463814458) (.w4 141059489719190826 128705479119144906 246187193884151574 229336043109420558)) (.seq (.w4 87188852105091490 216674685488806 165155444787185022 130257035926511242) (.w4 74805254387343058 106475260897854762 102391786318530274 61435034018186970)))) (.seq (.seq (.seq (.w4 209211097661769422 62701667073724594 143627342201950554 142361310383513390) (.w4 135885852641398222 160516059977680182 249602125460347970 353555506431735)) (.seq (.w4 133209551025800442 62702427340346410 13585756919372478 142361310383510310) (.w4 129691015151947214 254528702061940186 46940851040358014 102247672986012626))) (.seq (.seq (.w4 61716513289602770 143626796752766678 280849275282067446 139265820084046803) (.w4 212843781103046 118857114789938562 208648590038467858 94368461071523386)) (.seq (.w4 102247672986012986 61716513289602770 143767727514650326 283097806742688058) (.seq (.w4 254563830705358122 23609433079480401 86772536480046173 131945739714498390) (.w4 75226487646525434 141093625021270122 268179250608804170 1057311458526170)))))) (.seq (.seq (.seq (.seq (.w4 275073166941028458 70379481794174 174023130602210426 142075914218442326) (.w4 127723245811732562 62841176246520186 109988217665161446 137294189509936882)) (.seq (.w4 249602670933512178 135886943568469806 106476549400233270 155587072641699354) (.w4 129831907371454794 52004299625668186 146723300577181802 32585627101499474))) (.seq (.seq (.w4 283097484361011154 58942394000547538 118855843548172149 43844991236511566) (.w4 129127914928670786 58898649651811154 75648730135989926 130257035979458790)) (.seq (.w4 85359844461715154 61998499370175098 61293051027195614 102388427654761526) (.w4 137294189509150426 249602670933512178 135886943568469806 106476549400233270)))) (.seq (.seq (.seq (.w4 139261082843646183 500370255316158 57354153697287218 45958475952623530) (.w4 129127914928670786 127727742626762838 64249543289276750 102247672986012986)) (.seq (.w4 62561170147968722 61574534593971950 143767727496958298 162349263657570618) (.w4 80151432116507090 106476549400232862 131949368994726815 275072466946432050))) (.seq (.seq (.w4 40181787728609290 130256649344455506 280849275282067446 106472099802582574) (.w4 46940099306918406 277289031865409390 279159918483932386 254950210047378330)) (.seq (.w4 34271719587123570 57209902876266058 40462030049975946 146160337847649398) (.seq (.w4 146864042443608126 61997146475136310 61574534593971934 143767727496958298) (.w4 106472258744685062 2604637937535206 136154790 0))))))))
def a23 : List (Nat × Nat) := [(1065,64306597221903852811936270798040924275),(730,6021876403910419059496680221810825227998085265),(1969,3033173599813530001027798838225362118934503438),(538,3033260718413619301909715096279641203792871438),(756,628950013407322286212363739201),(167,5517171963105483198520167619502094),(569,5152328788693519036976444797247553),(231,5152328788693519036973696018178113),(1038,1557195825948840508242109879381920604208474022944549421060)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155171552998395961 141058609333870382 74379807853583170 130256572140818006) (.w4 71144761083764434 61856018134927174 102388393293974362 62279514782893786)) (.seq (.w4 143626796752766694 280849275282067446 283097806524845846 32584596246957010) (.w4 174021906536235935 141093259893087882 87188852105090410 135886393736102814))) (.seq (.seq (.w4 127727910130487814 61997146439356882 143626796752766686 280849275282067446) (.w4 189647898542312402 135602977442434818 128705491889231274 70384032743974)) (.seq (.w4 74381495668510482 125752938251879322 129834995320819490 244820516961195962) (.w4 126033081742857850 280849275282067446 85359329093946926 157699854014024314)))) (.seq (.seq (.seq (.w4 112383426633208182 91271037959178095 195135098268880570 3874208709680122) (.w4 70383901154954 43841460695406414 135323096020884462 41591825625714674)) (.seq (.w4 249602671058165306 160512924507512622 140386072112568439 23152886880338442) (.w4 1479081511165594 41592315254734922 280846393473048122 1760788591582223))) (.seq (.seq (.w4 252698174111551126 16959457944606602 70383777808598 207383674908771934) (.w4 97041219317337618 93241440124341830 59609050182387678 127727742642622526)) (.seq (.w4 94367090989403726 61434041914165062 62418985282111182 130258964448088450) (.seq (.w4 66924105382960698 61998112959044174 46940335526184670 155167468440981058) (.w4 137291921970633654 57069821547876870 14011843347546214 143345364592952086)))))) (.seq (.seq (.seq (.seq (.w4 97041219275921770 93522786288603034 23151396332178010 139826738485331934) (.w4 236371113658093346 277609190600937026 94367090959912494 62418985282112210)) (.seq (.w4 148838202671306586 210198669498453114 61856018164421126 143767727496958298) (.w4 46944523206201658 42719271718523267 57354626051544838 43841297667528526))) (.seq (.seq (.w4 131804903475445802 143767727495516090 277609237962359966 143306797109154106) (.w4 134898078930113418 2604552154316802 282671951912305110 74383922401840822)) (.seq (.w4 66925488249701326 160515037648982102 156290868514456886 236937976279011314) (.w4 272257940514082806 155171552885936262 277290080024337334 2604981438447726)))) (.seq (.seq (.seq (.w4 202451794098061326 277608855586938722 156290868514459214 143770575128170482) (.w4 148838202811552058 135747485855031139 61999762293983298 210195822018365150)) (.seq (.w4 280846393348397646 131351888661782074 252698174111553010 19352708208072586) (.w4 211147041735138 57352263819132942 126740437111473742 128566657075583990))) (.seq (.seq (.w4 70864170889841130 147286246370904842 94367090959912494 89722036522388178) (.w4 143627376485926642 272263901922137946 128429372762558598 280846393348397630)) (.seq (.w4 77339249657612570 28218328247769582 135179055533195786 178388904818186602) (.seq (.w4 19352708208067546 492587907874926 56789326803566594 1760208642317294) (.w4 127721089719144198 61997468667678286 236935944805877470 41592315313851514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155171552873356858 127024209758854958 39619439254603423 228909539975827302) (.w4 97041219086391046 89301859816902554 93520140509840018 70861379197405786)) (.seq (.w4 136308524710693642 128430171598161566 112380926826979170 210197857907973690) (.w4 89723398120476806 62560418559494866 156290868514850530 147286680017768254))) (.seq (.seq (.w4 277609083223740022 127727841522159930 54959197206056526 28364301213433966) (.w4 132508577979237010 85363465038535018 128567571954208746 123641669591564338)) (.seq (.w4 265931818875555462 239325986716583902 210339407144618266 130257315257587542) (.w4 155171552868634610 112523554101600046 273139319353581114 104362115487959685)))) (.seq (.seq (.seq (.w4 121814049460127786 117730669332467098 148696052145784538 127723245929042046) (.w4 148975413974994562 136277408650563138 143771678864775846 42968454039802170)) (.seq (.w4 146579410578772922 138666149341237322 208931787349628402 128567984227813862) (.w4 147284627066784234 128426890285747830 236935828772559422 61997837973260666))) (.seq (.seq (.w4 62418985282111198 155167468354605402 45815310664179502 97464574259433210) (.w4 70473979331674 46654857534967938 61998606894567402 210339406982090630)) (.seq (.w4 143626582004406950 130678728754139126 148838202588728446 46944286753098510) (.seq (.w4 249606506349928146 121811463838007555 74906497778990 12175130627866722) (.w4 1763120663432850 117730669380310394 2744658176709774 130115705788636754)))))) (.seq (.seq (.seq (.seq (.w4 41592727539748482 155171552873356858 46938991317425078 129554954861846099) (.w4 43845059951793998 198375393391610262 41591361763478982 155171552873356858)) (.seq (.w4 177682395577655086 146582082135852510 38880345113300526 212306711609642) (.w4 138416185286394506 130822481323957230 127726067659772950 148838202671697486))) (.seq (.seq (.w4 122659603866258190 32443424949864162 138415910532061371 140387395046801422) (.w4 145173444447898086 181204053977270882 32441561083874914 104082255453814834)) (.seq (.w4 85360166577310198 62137493100234474 236371113568831214 52851696634501710) (.w4 130257040293171278 130115705801215986 41592474136678018 99575692307668538)))) (.seq (.seq (.seq (.w4 2752715528537398 249606506349928146 89301473350029207 93241440154882022) (.w4 251573790327375542 104082255453821114 62279218487036406 62418972371388146)) (.seq (.w4 236938775120119518 130257040301692762 112523610078777330 128427500305715338) (.w4 43839818974333710 131241609880469546 137574681065756026 70474023766518))) (.seq (.seq (.w4 112523592771243926 46938991194480186 155171552737304146 49438328320892718) (.w4 45674857765078658 60870387506939094 130115705669881750 272257940429934210)) (.seq (.w4 249602671058161798 211990127393185582 275638822678629902 146304803439838794) (.seq (.w4 143767834880053322 60872947557408466 16959097128813842 236935429390238179) (.w4 130542591201316854 86345049787498711 135044515774138074 210473086))))))))
def a24 : List (Nat × Nat) := [(900,1544935861165049180868204252480127618452735863262997119006),(333,76775681804010220902309953),(1056,85407077217554847727900741481473097742),(1940,4888570806531660454973436861505601),(375,699662920420373548880425823047709484646479),(997,4888570806531660454973436257116191),(120,46954977411003270146183303622630671657017586860038),(53,180355972233211642990185396724365415595897160642854942),(1605,190835670292414977285503021097141594893361082773372958)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 112523519761127701 225992260754674022 135322971327634713 236938775120117974) (.w4 225958807311423322 155167468354604662 54959291658641198 7537133114820190)) (.seq (.w4 41589785422923026 155171552873356858 247913119865347886 61998606894567198) (.w4 210197857863403230 494194009248090 56507834647379970 147145525904082358))) (.seq (.seq (.w4 277609083223740022 272260105311293754 85220532874055814 130822799144162559) (.w4 130259441049868878 99580343763144694 262127448387787031 136170823641665158)) (.seq (.w4 61856018179496202 210197857907443994 143767727490404698 99575207099306298) (.w4 199748894898982526 135041818532187102 225959807885843006 273105079866427766)))) (.seq (.seq (.seq (.w4 148838202593713078 1479081512836691 3451970560786506 188805244161822354) (.w4 124063358197628930 155171552862864862 157277577184616238 130538562631045498)) (.seq (.w4 189929244568029982 129835777031081462 61433947440616618 136588367490124146) (.w4 57350541576969182 52848256212337718 135041801320858478 112523519761125502))) (.seq (.seq (.w4 277609237962359966 57319872511021370 251012987775551002 190771152831880762) (.w4 492600675075470 56789326804090882 2603688644516854 139123021016269678)) (.seq (.w4 283094787161660382 155171552988300446 19320235259009974 251568829571728922) (.seq (.w4 1478450197758422 226523926157525870 130819268670590618 146299675237488250) (.w4 277613335228911690 46939940364815918 210199773381336634 156290868514462286)))))) (.seq (.seq (.seq (.seq (.w4 249602670933512178 209914045310934830 106612648347895006 112526156848372626) (.w4 277609237962359966 214171256748446010 60870293048597469 114635149009950662)) (.seq (.w4 236933449342061590 130257074661431130 41589360314486770 155171552873356858) (.w4 148451200488381366 148694089217410429 46654857534965010 277604779571480258))) (.seq (.seq (.w4 60911765471826234 139158372982656881 251850661014603365 258359069762854062) (.w4 129410012577207577 124063349656717022 141375052773660506 143626582099431222)) (.seq (.w4 272265242089164790 209913985195675782 114635819130097386 106610535125027862) (.seq (.w4 137012259354122074 130257035862809558 280850129969942514 130538562631044222) (.w4 42118948052340358 108864409527193182 61858384649985482 143627376623557198))))) (.seq (.seq (.seq (.w4 139580946257878830 133915596498600177 188805437435352346 42999256339910470) (.w4 9501539418577946 775359748834794 30189116818128914 139119232988545878)) (.seq (.w4 161640997579328470 147145526010515526 157419680456183798 2748364859442334) (.w4 249606506349928146 148838202688210626 127723241423441538 30330150712414279))) (.seq (.seq (.w4 146860512107628102 114597225518010454 156296559345995010 56510282856992418) (.w4 146582528811009246 143767727507310274 280849275282071250 112523609938398766)) (.seq (.w4 273105638334989622 137015270112530555 240035017097645879 214698326533118543) (.seq (.w4 136591391183019370 250731066210848582 130257035996628182 148838202588729334) (.w4 280846393473040462 52144818071703591 187954930903876798 282956807101285206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114775345296639722 111117583696729710 146723300651108758 156714627231190646) (.w4 157560405093716106 148271584833117754 148587810366361726 236904029833731029)) (.seq (.w4 2748820105138302 272257940520112214 280846393473044614 3590547580162087) (.w4 13725867251668166 108723203886355154 251431609796462298 30610908378367198))) (.seq (.seq (.w4 136589737632923698 193449327855077794 135041827090664878 127723245811863638) (.w4 157419680456183410 277609237962359966 155167468348444710 28500510843445038)) (.seq (.w4 199636142388872294 166144721733225998 23151735805648586 143486243804873950) (.w4 130819268670590646 239332214358611578 30610908433681182 136307867491827762)))) (.seq (.seq (.seq (.w4 210197857907967710 145456998281714342 41596262331256630 143626581997461050) (.w4 249602671058161654 46939386312859438 133209542575034503 148694961152524290)) (.seq (.w4 64811848986726350 239753151355751930 194855006185915550 150241862540400426) (.w4 122095704777887906 100142507807677226 130115705925865078 85362820857663106))) (.seq (.seq (.w4 61856018179492138 109988217665162486 62279514783680242 148834079526946534) (.w4 155167468354609006 46939712871930806 86345840088881559 214561952705220470)) (.seq (.w4 130116195414904918 277604779796401978 111155048814678330 71792535868121) (.seq (.w4 102809961589051046 130260854249166662 114632554780888190 62561170148493026) (.w4 143626792457799406 2745813509279734 230461783979656138 277613335246212674)))))) (.seq (.seq (.seq (.seq (.w4 7432473350443322 135882270531587157 112528093882685846 109988234845555898) (.w4 137153452021581554 143767727632748678 123224241894789434 117730634034283830)) (.seq (.w4 123222704195439374 181341686222229122 156290868514459038 143631246331940666) (.w4 280849275282067446 70448339520943 129270043839499942 60450236720815086))) (.seq (.seq (.w4 254950304671141750 157134675118592214 129557166859294154 239753280108171654) (.w4 130261081834065282 130678728754142930 114633289331969150 61856018179492974)) (.seq (.w4 61293051040697178 102388427654761526 62279514782893786 143626792457799398) (.seq (.w4 280849275282067446 148838533377232850 253788293640686350 86350229535396470) (.w4 251009457402352394 41589257143912130 228350189325064862 130115705925865078))))) (.seq (.seq (.seq (.w4 114633289267875458 109988234845555582 137153452021581554 249602670933512178) (.w4 99575533387980590 111960458132655750 112563445777499446 129127974900931549)) (.seq (.w4 228390329980362450 43984427397877413 2746127065619954 40466174693146634) (.w4 272261982187750518 127727742626765146 62279514832309874 124064431876540134))) (.seq (.seq (.w4 139260734838213742 200766844091046990 181344241737206910 85359165793176414) (.w4 137153452021057250 249602670933512178 142498139424104238 114670410829073838)) (.seq (.w4 49610344967509925 40602771959513102 272261982160362570 41592684630052878) (.seq (.w4 254950210056031418 200766844065354098 124064440476961918 99575189779713466) (.w4 104304726 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1783,33897910350464392006081572817907064843),(432,34230176784591414408913002479789391903),(988,4888558422597352925149271591174188),(1835,316950433232018257398477348875),(973,5172611196785496793431006658846778),(1781,22931657571926577887336293030038716427),(1057,72845381595659518279049281),(875,76473450349106563608633409),(1622,2596457949037431497431568098009133),(795,519502119013536126506030614827526263978443511006438330378362523649565910917662198383327141892)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 130683229882223725 122655326168220982 61716513290127074 62137501728835286) (.w4 143767727496827226 142505277799469370 111996398550322606 29204255101485901)) (.seq (.w4 41592345317544786 277613335244771414 277292455141249338 43984427266409106) (.seq (.w4 131949626640368006 255092592699445190 3731130695356182 70379509319258) (.w4 149256665546032254 146723300777464658 181344224701648502 61856018179492218)))) (.seq (.seq (.w4 104077277515025462 137153452021319402 155167468354609006 224093744439697198) (.w4 43563048115441146 200766363055361634 282956867222576210 277609083223737166)) (.seq (.w4 130678728754143022 137155230211313682 130154609625603950 130817340321763277) (.seq (.w4 130111810184879094 229761721706681802 146722772442747686 142500123737654126) (.w4 109989471835327918 82546280079625462 62559696975104378 61574547441256146))))) (.seq (.seq (.seq (.w4 156290868513801966 46940494422152226 143771983815446134 46979707578290490) (.w4 130678484084660889 45673294476905871 129552128780996074 125365901598330934)) (.seq (.w4 244394675131060997 121531646711632914 253261214250372586 42715500652201226) (.seq (.w4 135882060040047390 254666235431685762 128430583907949742 143626581995884622) (.w4 122655003993640526 61716513290127074 129128498965972694 155171552773473498)))) (.seq (.seq (.w4 142216793465232310 250305648614940526 139263620996337146 126880921198992438) (.seq (.w4 12181653822087022 142082227706200106 135882128798975278 4018747337021870) (.w4 43707629501482178 249602671058158750 139225886474313518 251572476070795330))) (.seq (.w4 55100481357159574 152352984782143506 158122534750720370 280846041148493910) (.seq (.w4 43700843534290746 283097797938846646 1624556472536687 45676283754516342) (.w4 129552128831197126 143626332871792326 283097797947756158 155171552773475926)))))) (.seq (.seq (.seq (.seq (.w4 130009293819157430 225252594301343773 157139846266294798 72554073051304326) (.w4 61856018126276986 61574534593975078 156290851334064986 155167468484497210)) (.seq (.w4 99580343752399798 75650734833764606 1484257174291730 130256417545588390) (.seq (.w4 64249268399443502 61997146456655846 62137501728835294 172482263841181310) (.w4 61574534593973846 156290851334064986 249602670933511994 283097561929551858)))) (.seq (.seq (.w4 55244882413258471 4156091676691902 213436263157138706 221450483035605386) (.seq (.w4 130538407892422310 41589261516605118 280849275282071250 131985219158476206) (.w4 86203663857684709 121669455034128774 83813149383266694 61856018179492218))) (.seq (.w4 60730131101584438 130681305735827402 156292809913338638 181344989081178098) (.seq (.w4 46944523101477814 208751919629799150 137152657527082430 5707669145362286) (.w4 28077882745357378 130394822964088374 25403677290598350 54817404222375478))))) (.seq (.seq (.seq (.w4 211116983648806 56930059944394770 23296390145705570 32446959651986414) (.w4 146864038148247414 181344185925570642 143631246321062234 43702930823385078)) (.seq (.w4 280846393473041566 191336950162490798 213431547274921234 157138690823096090) (.seq (.w4 99576598588362106 51161970480450214 103515744963858158 142216565626965630) (.w4 129977618432328862 129131909165289386 102388393293974362 62561170148230874)))) (.seq (.seq (.w4 107455355248641774 61856018143316602 155167468354605402 283097643504833570) (.seq (.w4 213395775489253166 129130629149689114 280846393473041566 188236405758656559) (.w4 139267422003332702 118854404622980634 134477227926034610 172477621074198574))) (.seq (.w4 129127979192096722 181348725690142806 61856018176215674 102388393293974362) (.seq (.w4 137153452020795098 249602670933512178 142217085383024430 205239082838335342) (.w4 209491675009323166 193697558 0 0)))))))
def a26 : List (Nat × Nat) := [(1028,6862706752812843761723),(333,8892258481268308467777),(867,84747493579150823115585337830218784902),(1011,526799478126030572081570235997413620777075),(363,23295291828908951485667717840072680344577955602460),(11,38690238431662645835309085),(2011,510091748933575424788308533313),(1477,889390004041104568877440467212344917131129944027721667866256174952060729862627358)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 41 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec214242808230ff21f983cc474b0dc91ac22c785470a8814e6289c48d08d9117622ac3fc065a0ca618c02fc85b30a7c14f429e053b0a7014dc28f05090a1013ac22583c2062a0c4c16502c705640a50101813f01ae024800c0014 else 0x287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc) else (if page < 3 then 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c else (if page < 4 then 0x297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c else 0x29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc))) else (if page < 7 then (if page < 6 then 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc else 0x2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c) else (if page < 8 then 0x2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c else (if page < 9 then 0x2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc else 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c else 0x2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c) else (if page < 13 then 0x2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc else (if page < 14 then 0x2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc else 0x2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c))) else (if page < 17 then (if page < 16 then 0x2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c else 0x2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc) else (if page < 18 then 0x307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc else (if page < 19 then 0x30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c else 0x317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc else 0x327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc) else (if page < 23 then 0x32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c else (if page < 24 then 0x337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c else 0x33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc))) else (if page < 27 then (if page < 26 then 0x347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc else 0x34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c) else (if page < 28 then 0x35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c else (if page < 29 then 0x35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc else 0x36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d else 0x37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d) else (if page < 33 then 0x37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd else (if page < 34 then 0x387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a3830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd else 0x38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e))) else (if page < 38 then (if page < 36 then 0x397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e else (if page < 37 then 0x39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf else 0x3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff)) else (if page < 39 then 0x3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f else (if page < 40 then 0x3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f else 0x3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf)))))) else (if page < 61 then (if page < 51 then (if page < 46 then (if page < 43 then (if page < 42 then 0x3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff else 0x3cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e443c867904f201e3f) else (if page < 44 then 0x3d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e80 else (if page < 45 then 0x3e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec1 else 0x3e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f01))) else (if page < 48 then (if page < 47 then 0x3f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f42 else 0x3f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8a3f127e20fc39f863f0a7e10fc19f82) else (if page < 49 then 0x400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc3 else (if page < 50 then 0x40848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003 else 0x41048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c81150222043)))) else (if page < 56 then (if page < 53 then (if page < 52 then 0x4184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c82150422083 else 0x4204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c3) else (if page < 54 then 0x428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a11f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c84150822103 else (if page < 55 then 0x4308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b085590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144 else 0x4388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c32185))) else (if page < 58 then (if page < 57 then 0x4408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c5 else 0x4488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d1032205) else (if page < 59 then 0x45088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d1232245 else (if page < 60 then 0x45888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d1432285 else 0x46088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c5))))) else (if page < 71 then (if page < 66 then (if page < 63 then (if page < 62 then 0x46888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d1832305 else 0x47088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a32345) else (if page < 64 then 0x478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c32385 else (if page < 65 then 0x480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6 else 0x488c911522224434884910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406))) else (if page < 68 then (if page < 67 then 0x49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237246d48d891ad235246948d0919d233246548c89189230a46048be917922ea45c48b6916922ca45848ae915922aa45348a49145228244f489c9135226244b489491252242447 else 0x49b6936926ca4d849ae935926aa4d449a69341267a4ce499a9331265a4c949909319262a4c449869309260a4bf497c92f525e24bb497492e525ba4b6496a92cd25924b1496092b9256a4ac495692a525424a7494c929525224a34942927d24ea49c4936926124ba4964928924d2492491491c9235246248b) else (if page < 69 then 0x4a489489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d5279a4f249e293b9276a4ec49d693a9274a4e849cc939527224e249c0937926ea4dc else (if page < 70 then 0x4aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294bd297252d4a5894ad29525294a50949d2932525 else 0x4b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a566)))) else (if page < 76 then (if page < 73 then (if page < 72 then 0x4bca97912f1a5e24bc297812efa5de4bba97712eda5da4bb297612eba5d64baa97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a6 else 0x4c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e6) else (if page < 74 then 0x4cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a626 else (if page < 75 then 0x4d4a9a91351a6a24d429a8134fa69e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a666 else 0x4dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a6))) else (if page < 79 then (if page < 77 then 0x4e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6538c27174e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e6 else (if page < 78 then 0x4ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272b4e549ca53942727 else 0x4f589ead3d527a84f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a768)) else (if page < 80 then 0x51b6ad9577eafb154c2bb2165f28b95994a8e55b0aeb85764ae5576b2cc05720b9416822e875b64a81d7d3adc7601cba415c02e645f00b88967f2b025532a30544d2ea45beebe2159aaa735f4abe157c4afe754d4bc157a52eed59aaa2d14ccaa6459febd55495acd75e8ac0293db27b34f649ec53d7a7ae else (if page < 81 then 0x5844b9d1789abeb5e92afe94e72f15512cb0f9462aa385f9eb11d43caf0458ccab215172d0a5edca3857f9ae0356a6aab565caf0b5ac0b81157fa8d65984a5b558a28ab5bb8a5094ff2c865bcab7d94c3aa2f5458ada574b2d125e00bf19459a8985f60ba6d6e12d2f54c4b31579d2aa754e0b471446ac68 else 0xb78d7fca8295312b0455c0a96b)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10270 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10270)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 7, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5191) : wantedMask i=outRhs i := by
  by_cases he0_41 : i<2624
  · by_cases he0_20 : i<1280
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
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
    · by_cases he20_30 : i<1920
      · by_cases he20_25 : i<1600
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
          · by_cases he22_23 : i<1472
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
            · by_cases he28_29 : i<1856
              · have h := outPg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := outPg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
      · by_cases he30_35 : i<2240
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
          · by_cases he32_33 : i<2112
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
          · by_cases he38_39 : i<2496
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
  · by_cases he41_61 : i<3904
    · by_cases he41_51 : i<3264
      · by_cases he41_46 : i<2944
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
      · by_cases he51_56 : i<3584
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
            · by_cases he54_55 : i<3520
              · have h := outPg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
    · by_cases he61_71 : i<4544
      · by_cases he61_66 : i<4224
        · by_cases he61_63 : i<4032
          · by_cases he61_62 : i<3968
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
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
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
      · by_cases he71_76 : i<4864
        · by_cases he71_73 : i<4672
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
        · by_cases he76_79 : i<5056
          · by_cases he76_77 : i<4928
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_80 : i<5120
            · have h := outPg79 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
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
