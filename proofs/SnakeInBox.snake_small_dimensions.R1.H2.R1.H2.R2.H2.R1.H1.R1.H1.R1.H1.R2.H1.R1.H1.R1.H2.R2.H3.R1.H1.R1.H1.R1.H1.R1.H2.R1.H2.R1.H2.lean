import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2b80ad029c0a502900a1026809502500930248091024008e023408b022808902200870218085020407b01e407101c006f01b806d01b006a019c064017c05e017405901600570158055015004f013404b012804901200470114044010c04200f403c00b0024006c01a00640180058014 else (if page < 2 then 0x4d413404cc13104c012f04b812d04b012a04a41270498124048c122048411d046c110043410c042c10a04241080414103040810103fc0f503d00f303c80ed03ac0ea03a00e703980e5038c0dc036c0da03640d8035c0d603540d203440d0033c0ce03300cb03180c503100ba02c80af else 0x7281c907201c707181c307081c107001bf06f81bd06ac1a606941a4068c1a00664198065c19606541930648191063c18e063418c062c1880618185061018305f016f05b816d05b016b05a8164058415e0574157053814b05141440508141050013f04f813d04ec13a04e413804dc136)) else (if page < 5 then (if page < 4 then 0x91024208f023a08e423808dc23508d023308c422f08ac21d0870218085c211083c20d083020b08282080814203080820007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007bc1ee07b41ec07ac1ea07a41e807941e4078c1e207801df07781db07681d607541cb else 0xb282c90b202c70b182c50b102bd0ae82b60ad42b40acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa42a60a942a40a8c2a20a842a00a7c29e0a7429c0a5c2940a2028409e027109c026f09b826c09ac26a09a4268099c264098c262098025f097825d0968259096025709582530938248) else (if page < 6 then 0xd4434f0d3834d0cf833d0cd03330cc83310cbc3290ca03270c983250c903180c5c3160c543140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f90bc02ef0ba02e60b942e40b882e10b802df0b782dd0b702da0b642d80b5c2d60b542d40b4c2d20b442d00b3c2cd0b302cb else 0xfbc3eb0fa43e20f6c3da0f603d70f583d30f403cf0f383cd0f303cb0f243c80f183c40f083c10f003be0ef03b90ee03b70ed83b30ec83b10ec03ac0eac3aa0ea439a0e643980e543940e283890e203870e1837a0de43780ddc3760dd43730dc83710db836d0db036b0da43670d94352))) else (if page < 10 then (if page < 8 then 0x117045a1164458115c454114c4521144450113c44e113044a112444811184451110443110844010f843c10ec43a10e443810dc43610d443410cc43210bc42d10b042b108041f107841d107041b105840d103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc43f0 else (if page < 9 then 0x13144c4130c4c213044c012fc4bd12f04bb12e84b912e04b712d84b512d04b312c84b112c04af12b04ab12a04a712984a1126c49a12604931244490123c48e123448c122c48a1224488121c4861214484120c47e11f447c11ec47a11e447811d847411cc472119c46611944631188460 else 0x153054a151854014fc53e14f453c14ec53a14e453814dc5231488521148051f147851d147051b146851914605171458515144c512143c50e143450c142c50a1424508141c50514104fe13f04ee13b44ec13ac4ea13a44e8139c4e613904e313884db13604d1132c4ca13244c8131c4c6)) else (if page < 12 then (if page < 11 then 0x17c85ef17b85ed17ac5e917785da17485d117405c516ec5b616d45b416cc5b216c45ad16b05ab16a85a81684591164058f163858d161c58516105831608581160057f15f857d15e057715d856d15b056b15a856915a05671598564158c5621584560157c55e1574552154054f153854d else 0x1a146841a0c67c19d067219c066f19b8668199c66519906631988661197c65e197465c196c65a1964658195c6561954654194c652194464e193464c1928648190c63b18cc63218c463018bc62e18b462b18a8627189861e1868610182c60117fc5fe17f05fb17e85f917e05f717d05f3) else (if page < 13 then 0x1c2c70a1c247081c1c7061c147041bfc6fc1be86f21bc46f01bbc6ee1bb46e91ba06e71b986e51b906e11b506cc1b2c6ca1b206c61b106c31b006bf1af86bd1af06ba1ae46b81adc6b61ad06b31ac86b11abc6a71a986a41a8869f1a686961a506931a486911a4068f1a286891a20686 else 0x1eb47a61e587951e507911e3c78e1e2c78a1e247881e107831e087811e0077f1df87791ddc7741da47631d887611d8075f1d747561d5474e1d287401cfc73b1ce07351ccc7311cbc72a1ca47281c987251c8c7221c847201c7c71e1c7471c1c687191c607171c587151c507131c48711)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x209882520908232088821208081f2074814204880c201c8011ff47fc1fec7fa1fe47f81fdc7f51fd07f31fc87f11fb47ec1fac7ea1f987e51f907e21f807de1f707d91f607d71f587d51f507d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef07bb1ee87b9 else (if page < 16 then 0x23588d522f48bc22ec8ba22d88ac22ac8aa22a48a82268899226089722588942248891224088f223888d223088a2224888221c8852210883220888121d487421cc87221c487021bc86221808572158854214c851214084a2124848211c846211483920e083620d483420ac82a20a0827 else 0x25f497b25cc97225c496f25b896d25b096b25a89672598965259095d257095b2568959255c9562554952254494f24fc93d24e092f24b892d24b092b24a891d247091b24689192460917245091224188fb23e88f923e08f123bc8ee23b48ec23ac8e523908e323888e0236c8da23648d8)) else (if page < 19 then (if page < 18 then 0x28c0a2f28b8a2928a0a272870a1b2848a112840a0f2838a0d2830a0a2824a0628009f027b49ec27ac9e6278c9e227749db27649d8275c9d527509d227349c727089c026f09b926dc9b626c09af26b09ab26a89a826949a0267c99e267499c266c99a2660997265899526509932620983 else 0x2a14a842a0ca822a04a8029fca7e29f4a7c29e8a7929e0a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662990a632988a612980a5f2970a5b2968a592960a532944a4f2938a4d2930a492918a45290ca4228fca3d28f0a3a28e4a3828dca3628d0a3328c8a31) else (if page < 20 then 0x3640d6e359cd64358cd623580d5f3578d5d355cd4234bcd253474cff33e0cf333c0cef33b8ce93390ce13378cd9333cca3319cc65318cc5f3174c5b3164c4730d4c223034bf72f0cb932dc4b4f2c7cb1c2c6cb1a2c54b132bf4ae02b0cabb2a9ca8f2a38a8d2a30a8b2a28a892a1ca86 else 0x405901340490113ffcff83fdcff63fd0ff33fc0fef3fb8fe93f64fd23f40fcd3f2cfca3f24fc83f0cfad3e94fa43e84f9e3e74f9c3e58f903de4f6e3db4f6a3da4f5b3cc8f2f3cb8f2d3c08efb3bd8ef33bc8ef13bb0edf3b68e9a3a50e903a10e7c39a8e56372cdca3720dc63714dc0))) else (if page < 24 then (if page < 22 then 0x44c5128449111b445d10e442910143f90f743cd0f243b90e9439d0e543890db43690d743450cd431d0c342fd0bb42e90b842d90b442c50b042b90ab42a90a842990a142810654179056414d051413d04d413104a4125048411d0454111043410903f40f903d40f103b40e10374061017 else (if page < 23 then 0x49a9266499126349612534945246490924148e5238488521f4845210482120148011fc47d91f047b91ec47851df47751d347451cf471d1c5470d1b946dd1b546a51a7469519b4665197463518b462518045f917c45d516e45b116b4585160457d15c4561151454114d45251454505135 else 0x4fa53e84f9d3e64f953e44e0937f4dd13734da93674d9135c4d593494d2133f4ced3394ce13304cb132a4c8931f4c793164c513094c213074bfd2fa4be12f64ba92e84b992dd4b592d54b512d24b2d2c64b0d2c14ae52b44acd2b24a9d2a44a8d2a24a652984a5528d4a2528549e5274)) else (if page < 26 then (if page < 25 then 0x50e943950d943550d143350c943050bd42d50b142b50a942950a14265095424508d4225085420507d41e507541c506d41a5065418505d41650514135049411504140f503940d503140b5029408501d406500d40150013ff4ff93fd4ff13fb4fe93f94fd93f54fc93f14fc13ef4fb53ea else 0x526d4955251490523d48e523548c522d48a5225488521d4865209481520147f51f947d51f147b51e547851d547451c146a51a5468519d4665195464518d4625185460517d45e517145b51694595161457515945551514535149450513544c512d44a51254475109441510143f50f543b) else (if page < 27 then 0x548551e547551c544150a54154fc53e94f953e14f753d94f553d14f253c54f053bd4ed53b14eb53a94e9539d4e553914e153814df53794dc53694d953414c953214c753194c553114c353094c153014ba52e54b852dd4b252c54b052bd4ae52b54ac52ad4a752994a5529149f527949c else 0x568159d566d59a565d593564958e563558a5625588560d58155fd57e55e957855dd57655cd57255c156e55ad568559d565557d55d556d55a555d55655555545549551554154f553954c5529549551d5465511543550953f54f553c54d553454cd53054bd52e54b552c54ad5275495523))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x59856585959655594d64d59216455911643590163d58e563858cd62b58a16235889621587561c586d61958516125831608581d60458055f857dd5f457cd5f257c55ee57b15eb57a95e857995df57755da574d5d157395cd57315c957195c557115c156e95b756cd5b256bd5a856955a3 else (if page < 30 then 0x5bdd6f65bd56f45bcd6f25bc56ee5bb16e65b896dd5b656d75b596d55b3d6cd5b296c65b116bf5af56bc5aed6ba5ae16b55ad16b25ab96ad5aa96a85a9969e5a6d69a5a656975a4968f5a3968d5a3168b5a0d6825a0567c59ed67959d967559d167159bd66e59b566c59a9669599d665 else 0x5e3d78e5e2d7885e1177e5df577b5de97755dc57705db976d5da97675d997655d8975b5d657585d5d7565d4d74e5d3574c5d297495d217475d197425cfd73d5cf173a5ce57385cd17335ca97255c917215c7171a5c617165c557115c357055c117035c097015bfd6fd5bf16fb5be56f8)) else (if page < 33 then (if page < 32 then 0x60c182e60b182b60a9828609d8256091823607581b6069819605d81660518136049811603d80e602d808601d806601180360058005ff97fd5fed7f75fbd7eb5fa97e75f957e35f817df5f797d55f517d25f417cf5f397cd5f317c95ee57b35ea97a75e8579f5e757995e557945e45790 else 0x62d58b162b18a962a18a662958a1628189c626d89a62658976259895624d892624588c622d88a6221886621188361f987b61d187361c587061b986c61ad8646189861617d85a616585861598556151853613d84e613584c61298496121846610584060f983960e183760d583460cd832) else (if page < 34 then 0x671d9c667159c4670d9c267019bf66cd9b166c19ad66a99a966a19a1667999d66699956635983660997865cd96f65ad96a6581956655195164f593964d593464a5928646d90d642190263f58f963bd8e663958e463898df63798da63658d863558d363398cc63218c562fd8ba62e58b8 else 0x69f9a7c69e9a7969dda7569b1a686995a60697da5b6969a566955a536949a516941a4f6929a496921a456905a3f68f1a336881a1b685da156851a116839a0d6829a0367fd9fd67f19f867dd9f567d19f067b99eb67a99e667899e167799dd676d9d967599d367419ce67359cc67299c9))) else (if page < 38 then (if page < 36 then 0x6dd5b736dc9b6b6da9b696da1b676d8db5f6d79b5d6d71b5a6d65b576d55b516d39b416cddb336cb5b2c6cadb2a6ca1b276c99b256c85b166c45b106c3db066c01afd6bf1af96bd9aed6b75adc6b65ad86b51acd6b31ac96b21ac66afdabc6aedab16ab5aa26a81a9f6a71a986a35a83 else (if page < 37 then 0x7085c207079c1b7061c177055c117041c0f7039c0c7025c077019c036fedbfa6fe1bf56fc9bf06fb9beb6fa9be96f9dbe66f7dbdc6f6dbda6f65bd46f41bcd6f31bcb6f29bc96f01bbf6eddbb66ed5bae6eb5ba96e9dba56e8db996e61b946e49b916e41b8d6e2db886e09b7f6df9b76 else 0x720dc827205c7571cdc7171c1c6c71adc6971a1c66717dc5e7175c5c7169c597161c577159c54714dc527145c50713dc4c712dc4a7125c48711dc467115c44710dc427105c4070fdc3e70f5c3c70edc3770d9c3570d1c3370c9c3170c1c2f70b9c2d70b1c2b70a9c2970a1c277099c24)) else (if page < 40 then (if page < 39 then 0x7485d1f7479d1d7469d157451d10743dd0c7425d08740dd0173f9cf773d9cf173b9ceb739dce57389ce07369cd97359cd17339ccb7329cc77319cc57301cbf72f9cbd72f1cbb72e9cb772d5cb472cdcb072bdcae72b1caa72a5ca77299ca27285ca07261c8d7231c8b7221c867215c84 else 0x7761dd57745dce7721dc77711dc37705dc076f1dbb76e9db976e1db576d1daf7699da57691da07639d8d7625d87760dd8075edd7975c5d6f75b5d6b75a1d657591d61757dd5e7571d5b7569d597549d50753dd4b7529d497515d4274f9d3d74f1d3b74e9d3874d5d3474c9d3174add26) else (if page < 41 then 0x7b0dec17b01ebd7aedeb57ac9eae7ab1ea77a8dea27a81e8c7a29e8179e9e7779d9e697999e627981e5f7975e5b7965e58795de547949e51792de497921e477911e427905e3f78f9e3b78e5e3878d9e3478cde2d78b1e267889e1f786de157841e0d7821e067811df777cdde77799ddb else 0x7dc1f6e7db5f6c7dadf6a7d9df657d8df617d75f5c7d5df557d51f537d19f457d11f437d05f397cd1f317cc1f267c91f237c89f217c65f177c59f147c45f0e7c2df0a7c25f077c11efe7bf5efb7be5ef27bbdeee7bb5eec7ba5ee87b99ee37b89edd7b71eda7b59ed57b4dece7b35ecb)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x80a201f807201b805e0168052013804200f8036009801e00680120007ff9ffd7ff1ffb7fe5ff77fd9ff17fbdfec7fa9fe97f81fdb7f5dfd47f41fcf7f31fc87f15fc47f09fbb7ed1fa57e91fa37e85fa07e75f9c7e69f977e4df927e45f8f7e39f8c7e29f897e21f777dd9f747dc9f71 else (if page < 44 then 0x838e0e083760d9835e0d6833e0ca83220c683060c082e20b282ba0ac82ae0aa82a60a8829e0a6827e09d826e0978256093824a08d823208b821a084820a08081f607c81ee07a81e607481ce06f81b60698196064817e05881260478116043810a03d80ee03780da03480c602e80aa029 else 0x85b6169859a160857e15b856a15985621578556152853e14e853614c8526144850e142850213f84fa13d84e613884da13484ca13084ba12c84ae128849e1258492121848211e8472117845a115845210e843210a841610283f20fb83e60f483ca0f183c20ef83b60ec83a60e883960e4)) else (if page < 47 then (if page < 46 then 0x87be1ee87b61ea87a61e887961e387861df876e1da875e1d487421ce87361cc87261c787121c287021be86f21b686d61b386be1ae86aa1a9869a1a486861a0867e19d867219b86661958652193864218e862e18a8626184860e182860217e85f617b85e617785d217385ca17085be16e else 0x8a562948a4628e8a2a2898a1a28389f627a89e627889d227189ba26b89a62668996262896a259895e2568956254893a24a890223d88f223788ce23188c222f88b2227888e221887a21c886221688522128846210883a20d8832208881e206880e20087fe1f987e21f787da1f587d21f1) else (if page < 48 then 0x8c4e3128c3630c8c1e3068c163038c022ff8bf22fa8be62f88bda2f58bd22f38bca2ee8ba62e58b922e28b822dc8b562d48b4a2d08b322cb8b2a2c98b1e2c68b122c08afa2b88ade2b68ad62b38aca2b18abe2ae8ab62ac8aae2a98aa22a78a9a2a58a922a38a8229f8a6e2998a62296 else 0x8fbe3e78f7a3dc8f6a3d58f3e3c88f1a3c38f0a3bd8eae3a98e963a28e863978e563928e4638e8e3638a8e1a3858e1237f8dfa3758dd23738dca3718dbe36e8daa3698da23678d9635f8d523528d4634e8d263478d163418cf633b8cda3358cd23338cbe32d8caa3248c7a31c8c5e314))) else (if page < 53 then (if page < 51 then (if page < 50 then 0x923a48d923248a9226488921e4869212483920a481920247f91fa47d91f247b91ea47891de47691d647391ca47191c246f91ba46d91ae468919e4669192463918a461917e45c916e4579146444910643e90f643890d243290c642d90a6422908241f906a418905e415904a40a900e400 else 0x934e4d293464d0933e4ce93364cc932e4ca93264c8931e4c593124c3930a4c193024be92f64bc92ee4ba92e64b892de4b692d64b492ce4b292c64b092ba4ad92ae4aa92a64a8929e4a692964a4928e4a292864a0927e49e927649c926e49a9266498925e4969256494924a491924248f) else (if page < 52 then 0x947e51e947651b946a5199462517945a5159452513944a510943e50e943650b942a5099422507941a5059412502940650093fe4fe93f64fc93ee4fa93de4f593d24f393ca4f193c24ef93ba4ec93ae4ea93a64e8939e4e6938e4e193824df937a4dd93724db93664d8935e4d693564d4 else 0x958e5629586560957a55d957255b956a5599562557955a5559552553954a551954254f953a54d953254b952a54995225479516544950e541950253f94fa53d94f253b94ea53994e253794da53594d253394ca53194c252f94ba52c94ae52a94a6528949e5269496524948e5229486520)) else (if page < 55 then (if page < 54 then 0x96b25ab96aa5a996a25a796965a4968e5a1968259f967659c966e5999662597965a59596525939646590963e58e963658c962e58a9626588961e5869616584960e58095fa57d95f257b95ea57995e257795da57595d257395ca57195c256f95ba56d95b256b95aa569959e5669596564 else 0x97b65ec97ae5ea97a65e8979e5e697965e4978e5e297865e0977e5de97765dc976e5da97665d8975e5d697565d4974e5d297465d0973e5ce97365cc972e5ca97265c8971e5c697125c3970a5c197025bf96fa5bd96f25bb96ea5b996e25b796da5b596d25b396ca5b196c25af96ba5ad) else (if page < 56 then 0x98f663998da63498ce63098b262b98aa629989e6269896624988e6229886620987e61e987661c986e61a9866618985e6159852613984a611984260f983a60d983260a9826608981e6069816604980e60298025ff97fa5fc97ee5fa97e65f897de5f697d65f497ce5f297c65f097be5ee else 0x27839e0a7159c5270a9c227069c167049bf26fb9be66f89bde6f09b8e6c09ab26ab9a726959a0267f99ee66e99b666c9956653994a64f993264b992a648991e640))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3621 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 64, refAt (3200+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg51 : ∀ i : Fin 64, refAt (3264+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg52 : ∀ i : Fin 64, refAt (3328+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg53 : ∀ i : Fin 64, refAt (3392+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg54 : ∀ i : Fin 64, refAt (3456+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg55 : ∀ i : Fin 64, refAt (3520+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg56 : ∀ i : Fin 37, refAt (3584+i.val)<10116 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3621) : refAt i<10116 := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
      · by_cases he21_24 : i<1536
        · by_cases he21_22 : i<1408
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
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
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
        · by_cases he31_33 : i<2112
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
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
        · by_cases he38_40 : i<2560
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
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
      · by_cases he49_53 : i<3392
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := inPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases he51_52 : i<3328
            · have h := inPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := inPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
        · by_cases he53_55 : i<3520
          · by_cases he53_54 : i<3456
            · have h := inPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := inPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
          · by_cases he55_56 : i<3584
            · have h := inPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := inPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5062, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3621) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5062, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 509580344142280849 135886767596706425 135041749770635754 7256778291778310) (.w4 60882903317938178 3870850168194350 386410065724815502 288351474953159186)) (.seq (.w4 152352160582674625 31460246920172618 251428075006395226 2474174047527006) (.w4 367154079247176970 88459350588466161 170083052337174978 68048210107772138))) (.seq (.seq (.w4 445377455087096570 64951993748497654 212731925825094 367113959572570114) (.w4 282113348646279398 217516422136666758 192887932818358342 234411131131992106)) (.seq (.w4 184131024111211202 355299677219923078 247916161779175718 445368968232640038) (.w4 29064015835243766 171356501543557350 329121911743391998 235109140653086754)))) (.seq (.seq (.seq (.w4 217656412214073906 168962508430578954 83388947674019982 325611648072221502) (.w4 329823924103742766 258469519272513762 88458229726783346 142782530806811106)) (.seq (.w4 224412769426808358 238913154489458514 192887902752547978 234411131131992106) (.w4 505016856953164482 179094108349731230 168674500591424690 168816015337128438))) (.seq (.seq (.w4 453527340080633154 23724203429665774 224415990609937242 217514901566334062) (.w4 26388500476133446 56928329099584546 192887928461927670 420881242302519338)) (.seq (.w4 453577286388619782 168675166422766909 289990322758681306 187678635620769322) (.seq (.w4 117168213551948346 294075695727446490 152351962627513522 231865022818759258) (.w4 325465601797850702 509967475588796238 219073459144164078 224412769421562578)))))) (.seq (.seq (.seq (.seq (.w4 369230029978935122 2469539929725578 189509670417013298 509404495428660922) (.w4 168685143779883163 271699564914870506 26811125241942066 166846025464874118)) (.seq (.w4 364020823076970590 231731359229217298 7677866103739466 509826617534119950) (.w4 355438254202486854 293231292316060950 386824556784062698 224414534653122790))) (.seq (.seq (.w4 329125884476463754 332916253133976154 217375693111368242 189508214546565006) (.w4 509404495428660922 191335057467150387 466336723655394234 367114277550363618)) (.seq (.w4 26811125241942626 56787587300525190 108443923733484166 232149882298247274) (.w4 251428483042187706 166001604829839578 187674168721094810 155167219222521718)))) (.seq (.seq (.seq (.w4 248055052490842254 282115131057580786 369228432317683946 56506104144536714) (.w4 217656412213945590 169950449364310050 168962508430578954 100431631174711438)) (.seq (.w4 104502037179344378 166853241154113294 453535453391686966 56506116607115482) (.w4 332922098647762514 223988899250775074 171356501543557350 217379094768462078))) (.seq (.seq (.w4 217656412213936198 168962508430578954 191311273127262362 350086578950440586) (.w4 187679284439626174 51723009148126634 212504287839722 7248206572224514)) (.seq (.w4 119001219670676594 160515823795507874 142785258111175138 453536703299132966) (.seq (.w4 192887928523536538 217657159521075270 224275231651732102 282121139662166250) (.w4 168962508382474862 402450879704053902 394254731335644198 215961751222819370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128152454816900831 168683700571017950 265370264838411006 166854740271893814) (.w4 328129654271060098 167553046063689402 350091655895782150 154322772927255914)) (.seq (.w4 168967387483670994 318891510084212966 376970849649628393 4011188388048446) (.w4 234409555094477034 352292705215826 235388635757348430 394283265729828914))) (.seq (.seq (.w4 359478853586326210 355723234025738938 115897444523774598 507010695346195682) (.w4 135605790862813150 317860305710945362 30189151480782606 166008477169029794)) (.seq (.w4 234409554862084762 235390765973314202 134904074690959910 88458220966054902) (.w4 224270344169663278 321764621206100202 332926810321785594 7247982850410294)))) (.seq (.seq (.seq (.w4 192887378655781734 168967387340675626 509407948573055206 169945733726506207) (.w4 56508084012135462 235953033013696742 318891510077920618 80295884968768453)) (.seq (.w4 40747044442153366 23855015156718582 89022214546329898 148559274552272118) (.w4 314770351729873630 171360736381182906 238768431322569370 235671562325400222))) (.seq (.seq (.w4 217656412214073906 318840782041055818 111268457290735442 325741055100261018) (.w4 224411081509120254 142647251033110670 367962877189884378 187113795904938826)) (.seq (.w4 183173979399073950 30189151480779902 291545380242526882 235674654499471566) (.seq (.w4 224268724802491754 166008477169031402 350091784619239678 313779900826751682) (.w4 17663175577113594 183179906619605506 167833116434183386 88458229545116490)))))) (.seq (.seq (.seq (.seq (.w4 321378412036426210 224270404274688734 166012711920408810 168962508382475014) (.w4 115898981868051070 234829108879753218 509405981448673818 168677683112612951)) (.seq (.w4 46233048922002630 273383294849061566 234411131259135134 168966038723957402) (.w4 26391816176207370 217517074885063006 148551135651764510 494172522095346))) (.seq (.seq (.w4 321801453607519826 235953247761929302 328137131509880866 217656412212892270) (.w4 282118025656729806 80292774160742542 355719226821378726 251860694163991358)) (.seq (.w4 251573352284622134 167553046192923758 168962508382475014 54402355948362394) (.w4 234824036430452806 444669824707133646 226242150625516086 148551135669849858)))) (.seq (.seq (.seq (.w4 56928329134711538 183179661695460598 235953247815801062 509405972881806698) (.w4 420887542992638915 66750508192307718 389496752154282218 184585215514054886)) (.seq (.w4 167830376394723598 151363183821132738 89018198817444138 444665280770024694) (.w4 236092726915703538 218642373456239154 217657159521076746 282121139716954342))) (.seq (.seq (.w4 234409554862084762 238627315889541826 509402876230965890 23857454617238175) (.w4 395970671450886906 359097579360688794 167560824221277558 154325809593520902)) (.seq (.w4 89020342249916882 494632349274238 321801453607519826 224414534653383418) (.seq (.w4 235670810706647586 67252880853248966 186975180087299821 168819708982792890) (.w4 242290124375392854 30188915260596550 29486554960962718 62620410))))))))
def a0 : List (Nat × Nat) := [(3620,1020128788623789082386522914955),(3621,1111747535423129439927837196464),(2196,236859625289506137091893967865320927649809),(2048,61658795815498299962695687),(3622,5192821806774080997013775872008209),(3222,13061200104134636470336),(2487,60753651062868358904029197),(2265,2314983262865416269),(823,5192801998826499568583353219522577),(1703,5192801998826499568583353018195985),(1702,896306975896158227307958853677),(477,35957239593817927377365200755714456188699654427812812181076802936212765295481554460178793817515868165)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56506116607117173 321801453607519826 167556589540938490 238627565118362374) (.w4 236375838195653154 235670810706644190 394287942851956474 224412769370315422)) (.seq (.w4 128004603676178574 188381124785682490 23438497985141962 20903397679629066) (.w4 289147886790710262 69454231840555510 329822661220958966 80820717560882))) (.seq (.seq (.w4 119003353962577938 65515283113119058 453536256566953790 154320707242633434) (.w4 192883427379320886 235676793613654594 239758343983405606 238627698244521182)) (.seq (.w4 328136302634670366 171353005493923514 509404495428659454 90005285387671839) (.w4 99153681922989602 398360168850721498 168962198894087734 217088291344263779)))) (.seq (.seq (.seq (.w4 234827343530760230 476939709500953962 79595740828996785 191195998995285710) (.w4 164313725810054462 398362453842005346 187676492415314530 17667973056640242)) (.seq (.w4 30202719134482946 217097641215464066 234827343631947110 325460628197414250) (.w4 469713358103579002 476939709455602286 166844831789290465 342630879938451974))) (.seq (.seq (.w4 308290663245493634 138001798470243026 247913563371673982 89582527455236054) (.w4 117589764343663082 152351215546207494 166709385583862134 239049914881217898)) (.seq (.w4 169947670614713482 65231836597134370 476857389208253478 235670754883475842) (.seq (.w4 329121907428627818 261821467501728458 259736878222214446 271558243121433954) (.w4 88739700578793626 179091505625639994 251432614646977234 117732529002067162)))))) (.seq (.seq (.seq (.seq (.w4 191056206565146694 236094328919504938 329121907428627818 325460628213011146) (.w4 352073562259462 251478253390464830 327007911584926917 398399489445140862)) (.seq (.w4 124485033733066481 191479041964577322 168816041106936906 328137131679744870) (.w4 17106775754216046 469713358103576790 444664675182645074 127863661411506474))) (.seq (.seq (.w4 236094427726156510 329121911723595114 402729520779171878 188945243159075818) (.w4 179065492437670406 234403378555987474 88748448228682934 355436119690777190)) (.seq (.w4 150106996391744626 111828091614343518 169952807357058378 191060338417933290) (.w4 236098404765340922 239049914881217898 509406492527764618 169523362480167915)))) (.seq (.seq (.seq (.w4 100564861970230358 154325723719077710 88458040592636806 112100989439379930) (.w4 118996430597072758 223992910561480938 191061154312820966 238908528829731510)) (.seq (.w4 234403451860490890 127863501421787278 169951050624478390 166006711652522886) (.w4 342957620600183230 59471443745248401 106048689087259638 346993412295436038))) (.seq (.seq (.w4 364021415932136462 30612940270539850 471543379243631450 191338450390295842) (.w4 172338060428510510 156301249697355074 110834545334358310 166006703039646750)) (.seq (.w4 301404769775326518 192887928522611222 329121911743387690 251432739553350302) (.seq (.w4 234404053007018238 509406423866612154 345159611632888995 247919550583999594) (.w4 224274385741089242 239049914856444526 251432739553354890 234404053007018238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124345678398863502 25685216699683986 186411796250821342 168816028357296134) (.w4 251576019596804306 2464982691021474 188945144336553058 234827652746520830)) (.seq (.w4 167698782833939818 114603260299911542 98880564696779322 186411796524109554) (.w4 168816041106937154 127865121484644726 320005276717749498 111821047742670677))) (.seq (.seq (.w4 191196428595010439 82545060283093794 56928329099582754 191339815972317266) (.w4 121781121314132962 262448239549680626 177545995892237837 59469596913503714)) (.seq (.w4 182755194381074498 10203908193585466 334477031364428646 507997803289715590) (.w4 157563377191292010 107456360270597906 115057022141796818 148552943790000594)))) (.seq (.seq (.seq (.w4 230183135298525578 328141722905549238 217374816936333934 235953565599475966) (.w4 239049914881217898 170932833033200778 301394449073642474 124354848154040462)) (.seq (.w4 25685216699683986 186407613010346718 68047299321998570 7393904354721862) (.w4 251578794281604194 170937948337933642 301394449073642474 191056206661884134))) (.seq (.seq (.w4 169248097900500218 217656412212894214 167276285999036558 464086981168137122) (.w4 33290255158418038 362738161496146 102107828879953434 88737685855741434)) (.seq (.w4 271567318469129434 386821198069304578 119004393559233274 301401600058534902) (.seq (.w4 166009881440229598 192887894119879990 171357936076134442 509406492527765758) (.w4 408922541678308515 284785801961479398 330666841461823734 127871886313727054)))))) (.seq (.seq (.seq (.seq (.w4 224272023415362202 166851587669693750 112101410347887778 88738278595562690) (.w4 117166658568391942 104219694360234718 369235647749622250 234403451860489466)) (.seq (.w4 349669563593951967 100285298289613490 165584499399009254 329117500811973942) (.w4 167973887398877702 128011154888532862 177545807119977246 323344931416121246))) (.seq (.seq (.w4 104219097447858246 121389960047300346 89301052445100634 117167547583629778) (.w4 131107817447296262 166006711826189622 238913154505839926 166851445870896266)) (.seq (.w4 229765599096188066 163622888946473310 223984634291230018 329121907403854446) (.seq (.w4 509406492535493322 90848782565292187 154469373122907342 259452267975610190) (.w4 92115403057860734 402730985296563306 179091505625643162 251428074866545402))))) (.seq (.seq (.seq (.w4 355442592268751490 238909181859533446 301394496317630718 188945908689344742) (.w4 393157240191556102 442551925016435374 88458049153208174 144047944015350250)) (.seq (.w4 224272023609216838 442940259723712806 347275218118839982 301393920697112910) (.w4 234404117428115686 167691537176795430 179098175755956527 173750202590626350))) (.seq (.seq (.w4 114211952981511450 442589329819378038 354591041899930509 94229050756369698) (.w4 179096848463626778 442984750242532938 114774366048816118 166851205413413238)) (.seq (.w4 342040800662981186 93522936654529038 301402849804890394 443013582416451814) (.seq (.w4 170931522976556717 324478682859246270 191057984753441150 234403907031339702) (.w4 235534625813367686 324521009628910954 0 0))))))))
def a1 : List (Nat × Nat) := [(1607,633886962747375435618084823057),(2830,40213568967689718629247322442222117003),(1761,71122054667056245875515931324312690827),(1342,554657590790539431310845804561),(977,12153811585954951462751292157260253914711573032321184097206286),(3147,304927066285497814934341500547341545381921),(2305,221331612862501554719537308022847509911805344235305819275526389774)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89302177782107997 322784554289534258 169956067252315254 235390641376666630) (.w4 342066393283106078 19210879778624482 92399325959492230 165871072595874930)) (.seq (.w4 191057984753447194 245354146533153286 42714998367007434 170934081808873614) (.w4 64960510995927774 235390297808504390 509406531204487218 26390875436657159))) (.seq (.seq (.w4 67626500241557354 80573833455800986 402586618821249267 165584503584266462) (.w4 138527907084440222 230329164101519826 230356364140155594 143069756612219041)) (.seq (.w4 230464666109684858 226380461457479910 149960451822652538 102956909552376211) (.seq (.w4 165584499295066514 94508653172821842 366097604004090098 44262655224383858) (.w4 330009771673592994 224273041135581209 85090321398733034 217650643895133734))))) (.seq (.seq (.seq (.w4 230367629855889462 166002025956586397 4202485916572198 102988619301980997) (.w4 442983032296637813 89582110808019418 347272881495411546 168962508216537102)) (.seq (.w4 157845010248732234 169950956408088266 451570621986046478 217515674944215602) (.seq (.w4 238909181687830562 224412769519473930 30896944826225974 138390000365933210) (.w4 81920235870894 138983434808788362 391334083402074602 144618367211866578)))) (.seq (.seq (.w4 234404117482903782 239048427910566082 74906729650614 101965832962509266) (.w4 190921001164540766 224410527380085070 226522143834445110 89302474210061027)) (.seq (.w4 378949635398374138 239049631368941566 165584503584266886 509406252062806654) (.seq (.w4 182751277310454291 88459337725971646 235676476019381610 35396185196401950) (.w4 70375187088322 191052663054861718 226520915622957722 168118083283258474)))))) (.seq (.seq (.seq (.seq (.w4 320225012869437674 107738032808201542 442977070803913918 168122970827599142) (.w4 111821047814232298 191344403167776330 187683304143006578 101974031257934342)) (.seq (.w4 19646398200482258 280114828306881030 55527723384772602 171353469456159670) (.w4 101979796076045150 111825948432862398 310260966487296794 378941491260265070))) (.seq (.seq (.w4 310258492598987270 7670899689718066 211121265509802 50033712608116738) (.w4 185292944406939018 167693873661553378 323208806799311726 190183319969928406)) (.seq (.w4 88457860438239762 23153028388954738 492600584110298 50315191832870918) (.seq (.w4 394559049741698446 386255340354737298 168961185553126718 169239881350320798) (.w4 391362924186903522 238904766386870653 142501871868776010 224408977168732778))))) (.seq (.seq (.seq (.w4 169950418290579686 190209608494289538 442281075720654662 224412769421560462) (.w4 167693783507604790 509402390832415598 441999596583029391 126739951740593658)) (.seq (.w4 168815998155818242 177544054595857266 182757402124160382 507432499737333062) (.seq (.w4 347272851547167054 114774533557926034 223990625555909074 168961185397676262) (.w4 167553063136989806 187677368562551914 94376813660707334 186417242380773786)))) (.seq (.seq (.w4 45109347969471810 238904594502190326 95078217442730978 187676853166476874) (.w4 166569970945431774 18521369021485722 323254372168827758 217383707498981209)) (.seq (.w4 17075857361666358 404410906070417418 291514853007762678 58202641777760346) (.seq (.w4 16958869494497486 293932115259098586 234968428774896738 509399702185122358) (.w4 342070447822649431 285638249729167006 325461208159163606 190209599740121802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 509402768792689194 291548622839125243 92260375188275702 7249679486358118) (.w4 241161054409233379 166708672642621086 142219550701558703 321525891549466474)) (.seq (.w4 135321803113696450 321553582355844862 445370578893222389 352490173956750) (.w4 915014872137730 357172106737952678 148834625117559221 170928137403470598))) (.seq (.seq (.w4 394841748888784823 172197146835495678 241301783426701726 79729181202223343) (.w4 467888435522348951 509406531244208498 420600733569548791 278708248059513246)) (.seq (.w4 137751019441300270 390093035430816589 76351180535569237 35868421012003362) (.seq (.w4 186942878821064249 505288457499253018 150808870084774526 343469859674686467) (.w4 402440327625246534 509414417044677658 343471320225323863 7531197511443702))))) (.seq (.seq (.seq (.w4 351863064166818 509405989919721286 377707926249702755 278766520982897441) (.w4 134619507250236385 324719146067234362 170933278780916622 235534346922562270)) (.seq (.w4 509401321282148898 169945733852470183 249040790545702310 215544821668582710) (.seq (.w4 226523896165898290 189553758279374090 458776202630869741 168111992877548501) (.w4 361911268220896223 444137446539473230 131664183484555869 142790467773337242)))) (.seq (.seq (.w4 238910165246478974 402621678378226334 163611348511563701 11753193357617795) (.w4 46664705869129247 262933297351824002 1759955632458050 509400737316680614)) (.seq (.w4 295196965825708719 100148262041522786 100150143105339390 244292390637214494) (.seq (.w4 344886099570927665 138701409954114110 224412769421560662 137432972941005410) (.w4 113481212603337318 231586979643330950 239049536930396186 73819219992950811)))))) (.seq (.seq (.seq (.seq (.w4 445371034218332790 457051704577959206 165584503584271534 51726256398866950) (.w4 73867542709077574 238626078835414245 58619686292527386 292915643392264626)) (.seq (.w4 172054102884551078 86956129268734002 22452755469644141 167279856080329534) (.seq (.w4 82835778289474462 216249737458946842 161923416612649102 440625078321090850) (.w4 117168484152711605 226525326293797330 369368607170406807 162345642850847202)))) (.seq (.seq (.w4 422854499670006054 3026077236921902 45106930231476226 445337315712631670) (.w4 509411478895396810 6550883838364459 211125562835166 100529214705829950)) (.seq (.w4 64957813649782710 244582116351213570 238201323774347749 271275458113905570) (.seq (.w4 190634707023108750 226100639990092682 89019580774193442 238206477673638366) (.w4 340912890830068002 295063469498634746 377148584068328946 99866624746654553))))) (.seq (.seq (.seq (.w4 175155073742997982 144610606406248926 238908795148635758 172342466133465742) (.w4 59885753657795358 448462723211137490 143906794274366446 238206349031576286)) (.seq (.w4 303505708911760342 217938643043820338 226523896173369398 166844900201141298) (.seq (.w4 181953933928245906 324200003700723229 181910258398598398 19921267562719890) (.w4 22171726231732774 298258599949834850 230883266551296222 440198514854664474)))) (.seq (.seq (.w4 470104166952665113 324239534459792378 167561472825035953 88457022667432371) (.w4 88913620622576098 270043558427959729 328024122480469773 311137994666351689)) (.seq (.w4 2754579739646821 7672162364104466 492600589221978 50315191832870918) (.seq (.w4 143954811896006030 51027499691221053 51722751454021430 64105928093533674) (.w4 290462537447180058 67766374155880749 2069278034146 0))))))))
def a2 : List (Nat × Nat) := [(1308,51181484987956263105092347082519683077),(2689,19851011606574611390543),(572,4746363654045492713075338941669381),(980,329433378939762374624212566069186057568395),(2344,23097486555319193718788646010743922693),(1637,4908922542591564972957766645809291),(1636,15952318155651087777901367771397234693),(29,4095532995125516050437),(731,8356800943290654885911894036676636),(675,2497955716876767525763651032958373274950426641),(2296,190662413382125251424596115463),(2662,38386235837081799849385991),(2870,1761930388949408960401303486780326112420610062),(3605,2576091348025390707509530623877127),(1342,39281045829734053152357221268108009408477735821319),(1272,5753897187455221989932838225157345379319160839),(1771,2636202143976212355396007715843176879139697348592782131334),(1010,50059107489271025843141283025047057836150740353100),(2284,611187344295249845120045924497981309206668),(2537,153825244188212199503677044800524241698822),(6,11277618975455831428719592665907362),(1005,279806791001833871682140741637),(1083,348491518001455494818125443534629937430690),(2533,945824880326294209357924491319),(125,7180245378540783198338692331970577),(2988,945824577762743863131821842494),(978,9939524637952152894650057317802123),(2771,1059748007815677146199904886923),(254,62147656394205513266586640481027153925),(1934,18226527190537733783726),(1324,8264961052935719551030),(1328,40213893468910099815748177589496283275),(256,8681468059426198625004990800044172),(1749,2819517402074593847797687437631502),(344,58986399072403718099511682598218874885),(2683,1094395821141704592398430232730),(1980,6125718536685883715768225525784590),(599,335271401428356128279896177582715730062168533676589088),(2307,90674048666047114341654533),(1769,10425757761219398379892984045535311),(1346,155355232862620669048324101),(3259,161631296618535),(247,93091900048575593386901524),(3155,40213974625785311460321915983751168135),(2860,329433379000609601924010302832087192060050),(2720,10345093603374382801200298669236394),(2439,5395462653528090504239929574408203),(112,6856162586123229878266499396976654),(171,1538901157230841382991347801278113288934244358),(1023,581898014827521497854981030027),(1735,329432215297311536179156625867291682242699),(2703,90060065037489113550901404960705093771),(3590,2698708707715576143997359667134217153533796394),(524,46954977469535825569445625831536372618671044239396),(1319,60755496012003005790896180),(1337,940872213290266486208205643836),(617,63145875165677948612622458655080873989),(2049,85949712242713894004866452636237499162523551601211101260473764422267030601733),(3130,633902378359572664730563100848),(2661,42374274414507626060004957129020817553),(2624,1265247868795744893246865891474),(2029,8738694257613222418321733238698630055898092300612089868853262),(714,61151668373355731497566007683598123055),(1737,12052918154146096589475294332465866751725550530139069331095560),(2252,1551066592165614867707215888470803815566040758927021555740),(1292,10396137249612347658059719427270977409878360316089209970573317),(157,49185614515647033940504718289867669512),(3127,12153909668662813766281525830240577519628625060724515665068042),(1343,92386254646934171064070903120254050466),(2303,46953572530758916476783064690597535077129655803918),(2156,71122216970903146710382389336944689292),(631,7849876893227004904721352653815948),(1918,10953085562585710479585282100576396),(2330,5753788287127359938256884832170922014163402759),(2210,5731465761698202827302796959209487204025188366),(1022,132062990174158801484410260181637723189195728302630540927198887940),(2063,480514926131418355720719854015177054830599),(481,4237484626578352393190264016517016272186646587)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172338021683902301 466300552868200982 386401468334801574 37936421834659926) (.w4 397373808314094242 26388908481915330 63966947293070250 234967870697701378)) (.seq (.w4 509406539833475606 190489305066800043 39767761505813510 391042343444348950) (.w4 386396559000154286 217376225726501602 190634075669074954 37226174931515534))) (.seq (.seq (.w4 391040273184654442 60592670668435630 177402428242724610 337423727216890042) (.w4 41307717877699726 178962935691150498 236094311677499370 57632312874308782)) (.seq (.w4 217379257754650394 188804848941734422 171355092803982622 52721235819477134) (.seq (.w4 217384055597241054 10912242791421990 136595281271961742 322502658551122394) (.w4 169242716319455858 322540381148616038 248024567786177641 231731647111436634))))) (.seq (.seq (.seq (.w4 169245439211935078 330810770202068003 37240598633454018 157700738873892690) (.w4 217656407826440894 159810525802046023 492339796808372674 184019989107114838)) (.seq (.w4 111960101622846558 112007402212365050 476020630417910005 167833064945418806) (.w4 509406505474529306 238486642825530495 192745155127742266 101865803305916458))) (.seq (.seq (.w4 112531882332329261 117872863007016574 235670540015570702 304874370256803866) (.w4 187506825067563946 506032946060668982 266914455750644386 291678515501282994)) (.seq (.w4 352073539590674 117872863172822846 94227178080112398 192745155276905074) (.seq (.w4 235670540229744682 40794233087272470 105069840381715641 190207959071918862) (.w4 64258468414555774 101827711123393382 167561575693750914 217094767882210426)))))) (.seq (.seq (.seq (.seq (.w4 352606397077490 296470788890101566 331795271144116938 356677577131627258) (.w4 188947987465964454 17113200729992890 469713358103576790 192745155276905074)) (.seq (.w4 117872863044376618 235670540015570702 509404426693060118 296361980027115547) (.w4 25690409489871229 276202468576137778 219067004066145090 6550098012213970))) (.seq (.seq (.w4 188800309417293018 349521627669668070 284928343219704926 99581786881856130) (.w4 169247303240063506 291691254564989682 117870779878937962 83530806874016666)) (.seq (.w4 352657640456406 112384101126965054 343239095532063350 368946523604460729) (.seq (.w4 284928660932863514 386822151535530626 104500718673402078 343239095455518478) (.w4 438474377538248085 64818154329545218 51722751477482922 7951670239756310))))) (.seq (.seq (.seq (.w4 234679953286168786 236094337429608978 509402012737802986 456490055979280143) (.w4 222026438386856734 236094337429608978 7670208214401726 509399564588091710)) (.seq (.w4 45252297326501271 451703675872412930 170369930367408186 7388724628621022) (.w4 509399581768484658 266488223480328991 87615668967381158 58627323000240270))) (.seq (.seq (.w4 2710987052882034 3178698893493446 266526676097767402 64119182520944341) (.w4 45107746098053126 332921175587107186 87614285778983474 259873754433128006)) (.seq (.w4 166000475471551470 262596514561858066 57316389062911229 63555210364913806) (.seq (.w4 14003730337301810 222871159658841038 49057531076483270 254958684366375214) (.w4 370632259490743498 83528148170770534 51298825243394142 219764025664013742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236093718972930026 165723548806877930 64107689076524366 251576392955922806) (.w4 19922285478091278 56507890510140014 333309489002781234 166435495572734394)) (.seq (.w4 50039377823865386 786070286337762 14012461813799106 220467064517623902) (.w4 64113126768586810 87610613636469482 38646121101244558 165718479929050202))) (.seq (.seq (.w4 259977414685825002 448326091779801710 3307419046849886 168962061581878642) (.w4 171349616513454746 73678091687756682 215405905213456390 20758884961949730)) (.seq (.w4 82404352790561530 67911088934160822 21892613565421682 21927068838080966) (.seq (.w4 235670741994771805 85077333382240798 509404495256695334 30892796036553951) (.w4 394177240189966458 226525137312224449 142782998827270239 94508653175835158))))) (.seq (.seq (.seq (.w4 91310500276803814 140391006931325733 234820998888001426 16819708478955158) (.w4 44403104938786818 219627480065836190 2784652938909810 45250248705907605)) (.seq (.w4 239049914910053054 37796491903804671 175859426812563646 63555373573411714) (.w4 255932804465886366 175575331802644542 104640223275843778 174021923776695222))) (.seq (.seq (.w4 234686928350675786 220190507343355482 154606910767044718 224272100785850850) (.w4 248620356080572654 239049914880955254 7253072493222262 72320853279010)) (.seq (.w4 174590023320543142 255972936432818814 217233396408989261 442450125684021282) (.seq (.w4 176001521490668825 87614311491372186 302094537189298978 55100666026729202) (.w4 175571960634344502 104641528945906514 61586152547355554 352739279444994)))))) (.seq (.seq (.seq (.seq (.w4 255932705318043654 285063784857667354 132931898706297522 244393794747961014) (.w4 219627501566758970 169384282622072934 238909473686885058 104080700856015498)) (.seq (.w4 224272100785850850 217374400305764590 225820187259771518 429187012194441246) (.w4 306881530651848346 428235845522370442 175994748227619125 12043226851683878))) (.seq (.seq (.w4 219908903548957010 51448294619813946 211482090340778 26952038621446162) (.w4 29907337254994670 75088816904020446 225815819423516974 429184139954164482)) (.seq (.w4 222864635574163622 59333248830215042 75131319759475542 87055046617277609) (.seq (.w4 399630800786232198 250876261950100318 26812057109072058 70383776761986) (.w4 75085986293680446 341082450666394470 381059147442753042 249603293692236330))))) (.seq (.seq (.seq (.w4 229338633055317690 239047793186116354 169243631036209318 89019925419855390) (.w4 224553506912282814 175715034306909066 429191656088078282 300379394923762358)) (.seq (.w4 305015614105649262 162762920598909154 62707542740239766 175015886523938394) (.w4 103099618469550394 140249968791061270 30897240966373582 215405613118195658))) (.seq (.seq (.w4 171212220699318262 239049627329827534 154604393934821430 226528186718030734) (.w4 224553506904019830 174167961556422714 375676979145813542 104651758680377986)) (.seq (.w4 340373802580510250 215821395814188606 140250076293830650 229486044777878402) (.seq (.w4 30899135244343946 89019637869777762 217655875334252734 174316477039974630) (.w4 266841638 0 0 0))))))))
def a3 : List (Nat × Nat) := [(481,2329585555642967479417867705687161086082406526349054795807),(234,92157897622974627350431619467875520622341259514105428215402323975),(657,862817446248228311907297452806221636790052449445824964134919779614727),(282,240183641731053350054309109767),(2291,5192913425822004793959825212547078),(2311,240183641841733814496566419463),(264,137221714651938883697393741),(2193,740496970766726628759777167815831381491789),(1135,691532863842019492013587809766000645734492),(795,581894085523306704046077255687),(2621,15201076470879012135051),(723,2522144997769805901),(2166,124527661414501813350277259),(2105,1064701280236897823411271884942),(2438,319899656583456678602956185380070730825774),(2499,1544863271575066357298728050369557148244781786018904940551),(3271,25813116009624243438711046220898103031792279551794412465160199),(416,1522285400038285398),(1893,10506605125124502145457144356511751),(1865,699665742676847556048166046786067389095943),(243,83420198469856367481102340),(1846,5731661764008938028007156656334288406588825607),(3185,10773443529581233905701),(20,9887797112474236461063),(1890,5731461675983346515081998410253536374925950983),(155,891405083744572317036819292167),(1367,1135020364117147655),(1847,2028401911310838207374029935083527),(2800,1277579812614526227066931904541),(23,40213893468910099815761688388378443916),(648,39050494466424645852140866898775597066),(2114,517521505896519882932952244273),(19,2069016252955600722834175912288282),(2367,37818964349885962979152479184495535874374623420446),(3143,156559029879353422268047366),(1543,34397303894203026667599333131064573982),(1872,747778048831701852727888175115),(3042,4929044598488915417261623561947735704330199082),(312,7707939631619149465750567452901441),(2423,347129889687815920706427301341350673080384),(533,10035321535914378928133),(3128,1741118492282962798360392747043721708070628486132856397829),(2721,15275052624747687043219),(2035,396616379597918218024325657430410309888929698175655941)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 442100379250270157 174456514402258246 35685885076513250 286471176896316158) (.w4 175015019064656750 132933492188060598 103099618697744054 171214153443645714)) (.seq (.w4 113509047220769486 70163000342417466 89019637869777762 444665413984528574) (.w4 226523840350853498 175301639470782518 292714337428248618 256217577871446509))) (.seq (.seq (.w4 209492950670710606 208368193223853610 207242284726163226 209212570908956406) (.w4 210197711853655770 211323603171744246 212308739821475522 213012397199005346)) (.seq (.w4 213856796360251018 214560458032748146 150806350038111834 200346066377053762) (.w4 175015018943033078 215265378131056602 228634700784539362 213152095266740126)))) (.seq (.seq (.seq (.w4 222864635522388766 89021411440267562 175715034355411134 237782642042275786) (.w4 148269643508289518 226523840341940662 239055309360141174 173992972852342694)) (.seq (.w4 287180160108537094 168542829917049738 198797786309269182 10631717131851270) (.w4 197525440768968258 197243592078196750 196962336151503066 102814737735554798))) (.seq (.seq (.w4 211605241315269302 219909560700179918 229338624476256854 195138491349283170) (.w4 193449598537897378 224131023833077106 216108390017340802 174307839811983626)) (.seq (.w4 444662235663505614 237782641850784122 226528186718032386 224277873082831734) (.seq (.w4 509400282056568742 37933900676371851 227085248351243070 166566010900519230) (.w4 27949828339737146 6131098079007338 352288257017398 236229456948297734)))))) (.seq (.seq (.seq (.seq (.w4 225536981226427786 215827512050522386 169382792217958394 139685077648740410) (.w4 224276386904345486 444662235663503250 226523840350853498 175301639470782518)) (.seq (.w4 50455212448749610 30188978485704846 249602928852544794 215968674555565450) (.w4 222864635523962882 229486044777878402 154607387508677258 175295454838196706))) (.seq (.seq (.w4 429185815157086250 249568673386666222 340382358155365298 634888556845570) (.w4 218079389177025930 415673491377165174 429186265899276902 168682458098022542)) (.seq (.w4 370213457235088262 107598412016460238 305202152185474330 493661418227094) (.w4 174444342309355526 174867272397955278 165866747314248942 168818639642496706)))) (.seq (.seq (.seq (.w4 140250828000926498 115057614848986266 223563641376543618 225820144510642366) (.w4 229479473622751470 217655875334248502 237781211791168346 167701815100773070)) (.seq (.w4 105488104601008270 6127254082886418 366332800078442 470276308085707602) (.w4 170929869762933690 215827825583265162 217655875326384122 169384823742337646))) (.seq (.seq (.w4 174316476966966046 174133379628215846 101969668303171442 340944006654005134) (.w4 224553502616656102 429184139892168974 175828469988660058 176005034706280950)) (.seq (.w4 289568694443115886 174175468893973786 175570615889105746 72552385075029494) (.seq (.w4 165866464116409886 174309300076620862 166004985171613934 237078941464727358) (.w4 215411411536517722 429184140166628214 65231836614955806 64950353096542298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237782641787351410 55110002372491406 415675015957784706 171352958187673590) (.w4 166854726012863350 352073519928714 170939271465469758 429184139954165814)) (.seq (.w4 379464053674152734 30195808755061290 415675170781857878 444662235657605890) (.w4 237782641850784122 226528186718032170 429183250883614950 341052554828251246))) (.seq (.seq (.w4 45817669747157518 7247983080178946 225819220682155510 169384140896672022) (.w4 444662235663504030 237782641850784122 19644078835699230 415674814187641126)) (.seq (.w4 509406192122140902 18660561470264715 254076786937365006 19919669787824678) (.w4 260298007182508578 166854727230623802 147707170287850890 366975142010622850)))) (.seq (.seq (.seq (.w4 225820144114807134 229479473622751470 217655875334248502 239047793186123302) (.w4 175957645512355750 175725694411677546 37930894543619462 174027241286216722)) (.seq (.w4 175152956195275934 175575357670493102 371906640908454770 174175043843202494) (.w4 174307840000723566 225679415408400614 171213749707675626 172478076367084134))) (.seq (.seq (.w4 415674814187635246 303195175483027366 287324943358690070 167841852570928322) (.w4 162771540694737354 215411411273978038 237781211606751226 89021179614528770)) (.seq (.w4 171362883815155902 226522242558138422 509406192122140902 15130828412073563) (.seq (.w4 59322167996123438 175303481954208186 415668771166033962 491251004392941982) (.w4 429184139935814406 308117637500965662 56085867162043938 70383777285566)))))) (.seq (.seq (.seq (.seq (.w4 215399166175805870 55248867117340714 51581889410046466 218079389166143282) (.w4 282393054050158011 414131357560808026 50608160282447182 87610660607427330)) (.seq (.w4 237781211605440506 168960618383741646 113509502487302918 88460355803482594) (.w4 224553665830785142 415674814187641126 484314603410627210 26399340780781570))) (.seq (.seq (.w4 305049294175281678 167834796033905490 428203173844033994 175996822807453546) (.w4 225544201201190466 171213754002643218 45106964326453918 102252586579077534)) (.seq (.w4 89019925419855390 171362883815155902 226522242558138422 224277873082831734) (.w4 405585802911231910 362473891746878289 308997674762048226 215974073702089558)))) (.seq (.seq (.seq (.w4 174163958410713090 293333831787163174 145457182872244414 489563442978820990) (.w4 147708712428180310 223568301674924514 224270417274409722 171214067537221870)) (.seq (.w4 172478076369703630 415674814187635246 405585803051216806 489602316930327825) (.w4 225543187524037121 105946997190105318 411739919646535033 105910275476493166))) (.seq (.seq (.w4 27669856669470894 12596819118989630 174021915104707986 65239073830934634) (.w4 445377352272393270 405540435027886898 215405729081132290 218079337624967150)) (.seq (.w4 171213796914436390 429186265899276902 166716240161084198 311640361087216030) (.seq (.w4 160099405216293266 126877545264910662 225817309770878522 163051383416756502) (.w4 45810385598458383 352365912200046 158263890754345558 320833342))))))))
def a4 : List (Nat × Nat) := [(2831,302204807390727308340528156117644058279953),(2429,900800741793587217),(139,77076400360152264981225477),(2663,77076400360152264981331973),(1378,387956460814186014828343710746307727589381),(366,729599957202808232145571816607803011891205),(3478,435608287481233653626205952955377801977866),(752,76472195965996056597127313),(2881,631409871750367364623817244677),(2691,347130056165910708224475991462666512261184),(2447,1196452546976633496633174830828208462068783389582692248280049192787997)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 445377352170418789 226523642760337786 374861595394120294 429185815123923798) (.w4 106615500252189558 19638143485678450 313327346931674662 175713470890447146)) (.seq (.w4 224270403997345982 171214067721246958 173995884765450134 175297705497273918) (.w4 429184139954165802 405540417800966950 384259041062759974 503642935591250))) (.seq (.seq (.w4 406240046947572698 163608728368917026 366978363316177378 223568301398500830) (.w4 224279539486628042 237781211615009006 172478076365509326 429185613069746734)) (.seq (.w4 176004605299730846 40934970760570430 174176190314512805 406249950714214322) (.w4 379505571787381070 163611000406610194 366978363316177378 225537041392543198)))) (.seq (.seq (.seq (.w4 229479327593994470 171214067535386618 175292826132617830 420880817298020394) (.w4 174025158109893514 172486168090838154 366742256303145518 413698691322817817)) (.seq (.w4 170083065168343218 64247047858626362 28783481396199910 65239073830934634) (.w4 445377352272393146 40889551193581750 175153162550711178 229479327761379002))) (.seq (.seq (.w4 216249741686020074 169384823793850422 172478076369705610 415674814187635246) (.w4 509410778902769574 27655756369407239 68338163121071378 216249741686025498)) (.seq (.w4 326868182219981618 125189833729446758 78462028433919470 70890594435830) (.seq (.w4 237501222567346186 453962987240097590 237782641828770162 172479047271649998) (.w4 174163150948729390 175570577378574846 374866676340043450 380590232753876518)))))) (.seq (.seq (.seq (.seq (.w4 89021454636357966 170927820990518146 17949344873644850 224270344194429822) (.w4 172478076420298990 415674814187635246 405540164728729510 26671066550141747)) (.seq (.w4 65236415025589530 171068558551888222 175582405952082818 175148347589071702) (.w4 218079741359883058 237782628906506534 19638143507700362 405540164728729126))) (.seq (.seq (.w4 144619229358438542 369482553638719294 375563302714802686 224278758077305606) (.w4 226523642773444846 237788671964943222 166857390170641102 372326335451871374)) (.seq (.w4 17803848570442582 300274630696438242 28786187579757306 19638143457111302) (.w4 224553554154821898 415674814187641126 392552639777157030 26399340754961534)))) (.seq (.seq (.seq (.w4 166849633394170842 175160266200126290 380064415638168794 144614660770172822) (.w4 102251100597988634 226522204087454178 217655875332413670 410014929144720934)) (.seq (.w4 169523615614569418 71142987511707658 51723210968734266 26389101552926738) (.w4 215968262414205662 169384823742339074 306890490919457566 172484226697728854))) (.seq (.seq (.w4 305336803749996958 366975717550271110 217655875334247162 174597952016685286) (.w4 410089402716586542 167830432232313729 406250199943687558 222864635528421906)) (.seq (.w4 383026392634559322 170936878817676174 224271830024395046 19638207932209390) (.seq (.w4 26529803956891174 282954908780527622 216249741648922598 172197486217335554) (.w4 154606932247249454 226522204087454178 224277873082831734 410078970063040422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 504760343155643261 633776118903030 410039649452360446 216249741686280858) (.w4 374859250391783634 383026392651212278 170936878817676174 224271830024395046)) (.seq (.w4 19638207932209390 162916164085460518 168959630545981442 341928572333790078) (.w4 381446146634224422 87755169240125086 170375415000533450 134336949949344347))) (.seq (.seq (.w4 163047986223058530 363361695910399646 338121839450730669 381480049905434850) (.w4 171360259589604894 135184999895472178 172484226757626862 104087061676633638)) (.seq (.w4 118439230786484366 441013317561947010 89021179424609122 175295454655621310) (.w4 429185815157086250 419446359373846766 174871661840761902 89876415026500434)))) (.seq (.seq (.seq (.w4 96065647336428166 92819983653346770 215974073558831298 169384823742339070) (.w4 88457095671647430 239049627131383926 89019637869781478 224272100603275454)) (.seq (.w4 166011307315632366 94089653295714198 19638207932215542 38637806295952934) (.w4 174867826240337998 126594738804821574 132368442066282434 50037518310901426))) (.seq (.seq (.w4 11048225700249618 71191388815366 250872130453709390 17804600124186598) (.w4 215405621708133234 237781211605178350 127163122017964750 104087061676626434)) (.seq (.w4 226522204087454178 224553506904019830 166563416779075494 410052130757880222) (.seq (.w4 509412024451931734 410042299777199495 441003791201538714 224553554154820346) (.w4 217655875334248726 175992828498882470 78885554140982822 171220746074392382)))))) (.seq (.seq (.seq (.seq (.w4 173995060206443110 413572509292764766 175153119442964126 167834602422731986) (.w4 167548768247164778 216109004197927186 415674814187640834 106054044906731527)) (.seq (.w4 129413384119723510 225537140465273426 175295136869849362 288980843690661930) (.w4 379925932964250110 362904457986904958 415675067637764802 165869616350006087))) (.seq (.seq (.w4 264802925462104526 166564133892598978 71565015085552386 504626662015701874) (.w4 234264372130546418 52291233474217386 14568526921138482 383026392557355014)) (.seq (.w4 89019581796912014 175295454655621310 441007772590610474 429184139893087830) (.seq (.w4 415668771168000054 144329535253556615 87609260721744439 438901460453765122) (.w4 215549851203081042 17390397946139510 219909564727494442 509412024450226770))))) (.seq (.seq (.seq (.w4 427357580496634007 41728826514023926 92968568046945518 12458220891345750) (.w4 275495817446491530 504626662015701874 234264372130546418 52291233474217386)) (.seq (.w4 14568526921138482 383026392557355014 89019581796912014 175295454655621310) (.w4 441007772590610474 429184139893087830 415668771168000054 341923937725612387))) (.seq (.seq (.w4 175720063713882614 167833069188615458 234272949351022946 10768013460701794) (.w4 352653369737438 71846494248435714 215400914280712178 217938600136611830)) (.seq (.w4 441007721050348134 89019637869781478 172200655840946366 175295454699524814) (.seq (.w4 429185823568762922 71753619893326690 203723774499690153 202880230036674254) (.w4 202034950407263958 206714493369128682 0 0))))))))
def a5 : List (Nat × Nat) := [(2668,626468691908180150973803683985),(139,9408740278338899533829),(2710,410085578899416901031208180918936705350178507754053664),(2581,335271401450673207032180945495290168987083001129599008),(2879,6110751314452684418728352427161694625788567557),(3133,77076400360159416102510597),(1941,4649079464414272929838),(2699,68460921352846542690448811131691827205),(721,40378577071384386282742334894082756533025625071621),(2701,1020130602012450948686338482204),(509,13541058677968819052549),(1468,145505329913)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200768351670703701 199642473232668426 198516603389548322 197953687795078978) (.w4 197390772200871782 196827852311697282 195701973878904726 194998320795948978)) (.seq (.w4 194294650533517254 308292402678798282 213716303621592958 237219747692221310) (.w4 169519986271130218 6131098245471894 225672800996361678 215123807632955766))) (.seq (.seq (.w4 206117054841035490 216108390017734646 228634700784539914 222865108011128734) (.w4 237778174928424834 305335244787749634 366975717550271110 169382822382605050)) (.seq (.w4 217655875334248502 174597952016685286 213197656507482670 168677794925187941) (.w4 450021418545393234 50456419018017102 21744652799640566 193590340338647058)))) (.seq (.seq (.seq (.w4 172476461481666038 200349124268208222 112945435845399410 216249737346616606) (.w4 193027360322688386 223568314426791914 90146242205259966 231588061919121554)) (.seq (.w4 383026392713206138 170936878817676174 175295454699527766 174591707133974570) (.w4 71707921582599718 429184139893086822 116993950451040814 132367007410235374))) (.seq (.seq (.w4 145457178687778854 308156007354151010 775634646800954 175851712898203650) (.w4 72270910092421250 229338577294537206 216249741686282218 159248052634981146)) (.seq (.w4 148974769727148546 305337276202555830 366975717550271110 226523642814206714) (.seq (.w4 224553506904019830 71148029873427298 169382822349572086 193730377567121318) (.w4 50455100412727918 168682682492027499 175010466625040502 236237278379454562)))))) (.seq (.seq (.seq (.seq (.w4 70392414668594 72420572468281570 215968262414206982 115066355218061514) (.w4 104087061676625438 273247050221423074 217655875334248502 415673499973523686)) (.seq (.w4 237778174928425734 19645977286087454 23297120417157890 66500003026895814) (.w4 66534311270484074 168677189436248937 175011106575158526 415673499845865570))) (.seq (.seq (.w4 87329293072106439 111399061773062918 23303331165307846 441007720862386018) (.w4 383026392609000714 170936878817676174 175295454699527766 174591707133974570)) (.seq (.w4 71707921582599718 429184139893086822 50460301757317678 41871925025540158) (.w4 101273054812902246 398644250875072094 369511599626851182 32440976828601202)))) (.seq (.seq (.seq (.w4 225820182829269610 172058380803053846 88457392029511926 239049627131383926) (.w4 89019637869781478 218081077044783294 224271830024395046 171360577421121774)) (.seq (.w4 172199573416773606 171207754131903182 403154138410156651 165864488328172398) (.w4 32448518998656542 101552485389898578 10767987718429186 21743961292210398))) (.seq (.seq (.w4 117448554736982066 104087061676625438 273247050221423074 217655875334248502) (.w4 415673499973523686 172199573416773606 171207754131903182 234223030115964290)) (.seq (.w4 217652095600764362 101592828057688114 258326325274678101 415675016050977030) (.seq (.w4 406915147853140762 258328816023307318 634338799323470 174871640050961222) (.w4 175012171812375034 92828685344246442 172478076296963922 441007721050079850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148269643478665918 305337276202555830 366975717550271110 226523642814206714) (.w4 224553506904019830 71707921810133858 429184139893086822 193730266039124526)) (.seq (.w4 140388477415495043 193730244723282726 104087061676624574 273247050221423074) (.w4 226523642717475614 224553506904019830 415668771168006054 18798593129223555))) (.seq (.seq (.w4 341926991597076986 17949344023031334 332216186693691862 224270279696388902) (.w4 74099104756903462 174176190651498918 224270533125155286 217655875324549114)) (.seq (.w4 305014342926151206 508837886021939346 174867856220555374 27093334455681046) (.w4 87469322234050426 215966832029544298 223568314421024770 117458892472785086)))) (.seq (.seq (.seq (.w4 171348555825491226 171214410998286310 102248961775182310 170936878817675966) (.w4 218077907360095830 175295394575751462 174597951895181354 75978605361037870)) (.seq (.w4 362329116958851833 33428398494396746 215963993179236614 406252218625890302) (.w4 71148029506557314 305335206036047862 96760143634967174 273247050221423074))) (.seq (.seq (.w4 226523642717475614 19638207741630694 415674814187646886 15419437610600559) (.w4 369507588200532270 295493760907020302 60308575928254638 775634600394974)) (.seq (.w4 26952055801315346 172474769108566766 193737550164461678 305332169338983174) (.seq (.w4 96760143634967174 441012119048882658 170932493781375166 172192916313284182) (.w4 215827512049473766 218079337625098234 415674814187641126 429184139954164482)))))) (.seq (.seq (.seq (.seq (.w4 489556571157070383 12598503010141562 365705743762834 65239073830934634) (.w4 69890334243238502 217938578661247390 45392996324284470 78885553767430286)) (.seq (.w4 171220746074654526 78146667358394982 172335431791488662 370214655742645126) (.w4 140250132130104210 237074702239074138 218074299645368922 237789084236847154))) (.seq (.seq (.w4 175716125208413638 509412024490726262 155306204418181115 168679212386561190) (.w4 49333628629491670 225960920497849718 168955954082551802 148269643483125962)) (.seq (.w4 66224283486853558 237361009057007714 217938655817701890 175993816400204494) (.w4 366975717597317114 217655875334247162 224559760382570022 450017427354400910)))) (.seq (.seq (.seq (.w4 172335689737120746 175996822722775138 171213754002511850 140245506458065510) (.w4 366975717597320066 218077907266114298 415674814187641126 21469319994218726)) (.seq (.w4 425627371076125326 168397741652118550 175859950966473786 153907741586690806) (.w4 101545712203802930 85639566971187050 86069704016592898 234264792891462426))) (.seq (.seq (.w4 215405716034749894 171213805542512634 168955954082552422 223568314381701010) (.w4 366975717597321406 124205358304008422 88739756107960078 71288754305437818)) (.seq (.w4 229479129972937374 217655875334248686 66265270368677414 174167974176042529) (.seq (.w4 61296543005220698 150809219222284570 86074007573826854 216249741698863898) (.w4 427108249052320514 0 0 0))))))))
def a6 : List (Nat × Nat) := [(241,1489713961170928644457484456562329352509949766418526222712575292080159),(165,911161652015353446086694273041),(721,160186434586049757898285061),(2360,124526923486177769851985951),(139,1148527866008166405),(283,345747988578293695896341167798278582050821),(506,4132570630350405484590),(470,710542816380599803472959420647671551107077),(3034,20293683279712256436636030596527381666094258927723495409251077120443711448557796912914976291407777920553522028549)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19638254819422057 223427585527582610 366975717597321406 231588061919123686) (.w4 226523840341938938 239055309360141174 31737091074666406 61332959969226010)) (.seq (.w4 175582019384975549 269025024395252514 150520614540086566 58338294218691466) (.w4 353374890427126 89019581822469978 223286848038840510 224270305214141178))) (.seq (.seq (.w4 171214067537221870 39904440346019082 429184139751003022 39946947709440886) (.w4 70579968550581429 176140223061103458 39949808342073902 166704437576270277)) (.seq (.w4 71425957106976603 17101565549414378 453950759628636170 237782641828770162) (.w4 174973904728032962 59322258105771874 225960929091460610 64259348784155018)))) (.seq (.seq (.seq (.w4 354734179515468154 58629471363470166 58348722276211198 217938896498524578) (.w4 223281883070535734 316031401076922574 70585178427957962 171211434682290474)) (.seq (.w4 229338740284265346 170936878817677742 39911922211948378 226522156519330702) (.w4 224277873082831734 250831170168106918 306597904724853486 379926190985381150))) (.seq (.seq (.w4 225960928984639330 393548028739523470 412855378605047814 402299920955417150) (.w4 234264260584215382 352163743598022 176001873617421946 127161038898930378)) (.seq (.w4 89020741430479706 69887362258244482 170932502370650070 420880804176922458) (.seq (.w4 229338590104192110 218079389164575098 171213796914436390 176146064337214054) (.w4 39949808342073902 106901446372958993 172335796952304782 410745291460651014)))))) (.seq (.seq (.seq (.seq (.w4 377957459414690110 113507483985715290 146582357021101038 119137236778028298) (.w4 175713470916528754 69887362311328610 229057106487871446 226523990665664750)) (.seq (.w4 176140261836395266 429191656086114198 175151431655526471 15982292757713774) (.w4 167691588942377146 176138135829288942 444667333847225126 224559760396327290))) (.seq (.seq (.w4 16959015744641318 39903551587155974 217655875141571202 217938711807733286) (.w4 411739918794995854 13581500949402478 416377230220141342 55240308280209410)) (.seq (.w4 70307512991290242 69181063476347702 16960570361054886 461703016463138818) (.w4 224551861865361758 226523642762697082 239047793186116354 140390732041491342)))) (.seq (.seq (.seq (.w4 217655875160445734 237220284779933222 281455338193492074 216249741883157785) (.w4 43149454450202666 27655331182482314 299419494117737222 69172860088432558)) (.seq (.w4 149956311432757998 211108380355858 448461997525241662 449165839836328770) (.w4 225960890385106902 218079389164181882 171213796914436390 166716652682287718))) (.seq (.seq (.w4 237220284417381158 175581233072642154 415668771169443646 438890344308258958) (.w4 319444001587790306 265615718842314121 43144769935575410 154609023852022158)) (.seq (.w4 405960920933667670 223568301496805566 461703501953439946 319403736289576762) (.seq (.w4 168956740364604258 219910913505831118 224553506922502742 218079389164181482) (.w4 176138135829289254 39904341561901614 429191656128189302 11048383798032526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 17099757468725434 367535961955435786 52012730575557354 234126688221466694) (.w4 281412169486899770 215403813353755430 175295197001357294 429184139954165802)) (.seq (.w4 509412024306307982 405827845747803247 168816487779208486 26952768977441646) (.w4 642727208229842 89019560333740942 105493946811749202 223568301618564010))) (.seq (.seq (.w4 71286426603819770 224553554154820450 171214067537221902 19638254934891110) (.w4 145598131103797138 174316477217313574 175711972037563254 105490187865796134)) (.seq (.w4 474782106869371498 70580793569653814 145605595575299598 224553554104625358) (.w4 226523642773444878 239047793186116354 39904397284021134 175301639412977554)))) (.seq (.seq (.seq (.w4 414874477320673322 82129822814249757 308146416557432606 217653174011895610) (.w4 509406050191611954 275220226738790175 225960928992503114 216109004197670438)) (.seq (.w4 160375256803938942 164039105722781990 59334713512629014 82129144329078518) (.w4 39904302979420798 444664670874179690 226523840350853498 119697618259483238))) (.seq (.seq (.w4 60167774056420210 353804420187702 247775003719698238 414829104964764470) (.w4 217655875286929298 429184139751003022 308393529020198438 413850208996234018)) (.seq (.w4 27655331002651478 225820183193387182 7534680655861750 175151019105911542) (.seq (.w4 55944987795988254 65231836649948562 28929115350053342 175715034532877182) (.w4 470279628269097846 237776585888303062 39904397665440462 27705646622649894)))))) (.seq (.seq (.seq (.seq (.w4 380911202862178877 406241266413284850 27655747566122730 105347235071990026) (.w4 60167774056420210 353804420187702 247775003719698238 140257566725702454)) (.seq (.w4 174028546681541506 19638254842885174 174316476988594790 27705646855160942) (.w4 99294432097807821 89020299064319898 379644741544652058 86211274700168942))) (.seq (.seq (.w4 175994336028201762 120273380474430006 27660179995691630 81847403069115314) (.w4 26671461348870070 174021915148617106 237220271623180454 247781918636705598)) (.seq (.w4 225815454410539830 215968679035607278 171214067537221634 176140261836397158) (.seq (.w4 140246124931645998 217655875522990978 509412024674358142 443957740992235183) (.w4 174172204748310166 225679454083943734 176138191705675770 175575379120554542))))) (.seq (.seq (.seq (.w4 174308707323162126 104080090867893358 71288754431527394 226523642717472430) (.w4 224277873082831734 280329438274989990 51722996475042361 26389101552926738)) (.seq (.w4 25826130358207251 295443974716463098 7812504713233286 70388072251526) (.w4 26248346909737730 406247313728145826 176140223224682474 175293904143843886))) (.seq (.seq (.w4 94658620498581546 415669389643027298 60167451880397010 280320547883258574) (.w4 305471987990336341 172339907268779830 175293143934639582 305510621256029058)) (.seq (.w4 313357333216433033 83114809263463310 45678044492400010 175012433705243498) (.seq (.w4 265512569981965090 280282322415066590 117450152151026130 366980068338110582) (.w4 261068990 0 0 0))))))))
def a7 : List (Nat × Nat) := [(435,742816012805300776161297702917),(470,21103746043024152475407620529071464453),(1041,42207532633538165166690699983083274256),(96,7383539911742013353129899666522117),(2269,86401726465659661171735246609575968778),(2070,10060701633917669228081708243746928),(283,7379359719654087188485),(2947,68009456713043100221833221),(427,60451714827953313658699781),(196,6105322234180397337855891924582406),(186,90675782637483041092878341),(2170,27520775792313345069326077884772693243822648374394942847901728),(1991,352170009871899988998040372456382306646384719090147430805076201374944153831676324436919212524455275901531815246836522964786622808069)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94651177364692765 175571852984387562 224270550091509262 229479361952553234) (.w4 175295454699526122 239047793124120618 174303978640060326 436193321662219374)) (.seq (.w4 497441976582221202 72133153410724342 63545198689323018 216249737353824006) (.w4 39904397468439414 237215182121666542 174028478221589074 169384823647974454))) (.seq (.seq (.w4 26670516459876262 71062442147850 65091094826649398 19638255163487118) (.w4 71475005549653542 71428718582242065 94651185956854034 39904397331207010)) (.seq (.w4 239049627329826622 175295197009352942 69890514763716650 237776585888312846) (.w4 509412024687727310 140400739457599471 4996311899640530 174586845110272010)))) (.seq (.seq (.seq (.w4 414825892328584078 215546036900795226 237782628906506294 19638255176848078) (.w4 398464233077419558 140392969861801462 429191656149293730 32032958312845958)) (.seq (.w4 24981718243280790 408772046019177754 174598424314711706 225533970490667918) (.w4 229479361952553234 217655875334248502 176146064402094694 341927047431651886))) (.seq (.seq (.w4 19356719689438066 408822765321389166 170928855882868925 224270515667540878) (.w4 218079625395771666 169384209565817126 379827982047195046 406239475277836141)) (.seq (.w4 427250472643008506 181905636878266989 352657681887086 28929115207702634) (.seq (.w4 408783624963043806 175153119582819182 224272070397854246 217938578670819602) (.w4 237782628906506294 19638255176848078 415669389799134042 70303702569302158)))))) (.seq (.seq (.seq (.seq (.w4 145605600094262146 341927047578850174 19638255176848078 175289759593599622) (.w4 312623062402144298 149538437102118794 268600445103836354 229479473552624930)) (.seq (.w4 356174227240980286 406240845373978425 174174103123863434 39906411760779818) (.w4 69889732983067490 224559760396327290 237782628906506534 65231836614951622))) (.seq (.seq (.w4 415668771169448846 409590818304104502 406243869164242090 320392455261328214) (.w4 89300880671058390 103515590320785874 312653675578855066 356286889399166)) (.seq (.w4 174598424314719706 225815445467378574 215968679035607278 171214067537221634) (.w4 429186265899276902 240314353068741518 172480434309629038 509412024450360338)))) (.seq (.seq (.seq (.w4 131519777884119735 104083320718168918 170936878817675966 224270515667537210) (.w4 218079625395771666 169384209565817126 174304597106700198 412544712039404418)) (.seq (.w4 284644600424239802 89020299064323354 175853598525950542 120264876310866470) (.w4 175153063525943690 19070524886160210 216249741695457554 247775059295410226))) (.seq (.seq (.w4 229474629103587494 237782899535321738 69454764460539918 65231836642215458) (.w4 415110580118303198 172478883825521538 312648929693341750 175289759593604114)) (.seq (.w4 429184140119840810 85922183719139470 375569526269743842 55944837780149078) (.seq (.w4 65239060725434146 70593558029087070 327431124788911338 174312920761576982) (.w4 225679415411415314 226523642773444982 429186265899276902 240314353068741518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 172480434309629038 312699060774708242 175575207271270165 375570952387105674) (.w4 375597748723063022 17803840277255037 26684933548256806 356136225398915782)) (.seq (.w4 464368671149459262 175715876025599938 424828497818751742 226523642773444846) (.w4 176146064402094694 175295875558605358 174172556932356138 415669389771866622))) (.seq (.seq (.w4 55250924611025038 55948479593649026 175007077847729954 453959937813322322) (.w4 215405729286795614 169384823793850422 16684726182156938 175159402981296522)) (.seq (.w4 224275102786847254 174169284169904038 224547880585331198 19638255162168190) (.w4 373002146528308774 174590216654359230 170927833598732478 17949344873655782)))) (.seq (.seq (.seq (.w4 224275102786855606 176146064390428910 39906411760779822 324940361628980086) (.w4 94092329215529765 39912175838628482 7108936744018962 170086513924276427)) (.seq (.w4 342356338232863306 6967427336049522 172484226609119418 215827791223527690) (.w4 240314353209907194 165865772356928622 237215182122722322 429184139963472466))) (.seq (.seq (.w4 353550977402658 312653658706609982 415668771169441846 55250924611418254) (.w4 240314353435873902 229474629103584366 175295454705556106 70303737921607722)) (.seq (.w4 169385128746359382 353551030235046 312653658706609982 415668771169441846) (.seq (.w4 19361851468527758 174306246379373090 17112234348717746 65239073830928394) (.w4 174598561719851906 39908993035215542 429184139751003022 509405994541062382)))))) (.seq (.seq (.seq (.seq (.w4 19211258037305903 244084437971052022 448890562291767898 29063869824971982) (.w4 218079380693516290 6088115542758046 7671904740509226 10628293858892806)) (.seq (.w4 174025003425005586 217657120864933878 367541205893055022 10668061347746686) (.w4 89030757342587069 103377047560587678 235805986107633174 225679415408400614))) (.seq (.seq (.w4 19639792578533354 140115386125193934 174307822674449270 10676410764170110) (.w4 385988099267692581 71891374508074 168969208641034850 439222062499697414)) (.seq (.w4 52005081075485049 222163125692860646 217657099269648578 6100300050929718) (.seq (.w4 215821159635551786 69006469874653178 150528173397182394 14149488666411430) (.w4 220753517280430318 273389780542890038 51722751479062438 324892494038762298))))) (.seq (.seq (.seq (.w4 165859454705800066 30893259740480622 215404084241829774 218079389164705786) (.w4 169378166586282870 172479107157665282 28465376191262246 446208222018863942)) (.seq (.w4 172199582192175486 85359865157227166 323627441538138122 217657099408972666) (.w4 509404594197698610 155306204418179375 148269643483131046 237079542756088246))) (.seq (.seq (.w4 446216957836342274 168397737182965398 168675179060200650 304774811840087582) (.w4 65937809027563694 396105663130305930 168958002646680838 229479370542487818)) (.seq (.w4 217938591546546154 217655875334248502 172199612162441774 415673435496064514) (.seq (.w4 119706795590006926 175716125230574066 59320969597356942 295481073526703646) (.w4 63976387811936014 75585202749646 273429844124041518 0))))))))
def a8 : List (Nat × Nat) := [(1707,7711662370695232217121),(3035,60485958956990573388840144115798777861),(2530,345765935083303427482272140984159292252305),(2668,263419687575356292948229364569914662140847309783236688),(127,900800741793587229),(50,6815404643736215653712749515776017),(139,109961028689925),(2432,7379481336635302584337),(3120,11601929388157620512093008136394632928702943698949),(2308,702377368173651706912838842064880946782213),(283,34397831259137154139614583689601998853),(3170,21270224070956259679510632367806341164),(75,21270224070955957448163826098296569861),(555,281787033492302447499580376458306179538949),(1942,42989213903325644387061038094255066201500356169706064281520036951426543168391521715488392335092063044393936328458965745320116229)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 224553554154823257 215968262414211342 217655875334248502 172197486014180902) (.w4 509404538316203522 225824830068137563 7224327578786062 3884791751966722)) (.seq (.w4 247115390970173494 411775392124965741 105345847713402593 470279052702846734) (.w4 366978217350598242 379642091531996974 175996509263695178 86204333858820998))) (.seq (.seq (.w4 224273530828687770 224553502619670802 175295454709356814 247069980287899690) (.w4 415673341006784002 311248404299495566 69456448106344302 237355764828930806)) (.seq (.w4 415682025689258090 26720484252653546 225818640980188801 138382256452606230) (.w4 247639132169378482 69464471064875626 104078836826442882 89020341974667114)))) (.seq (.seq (.seq (.w4 26674970303211710 225820144260419766 19639792585611502 342351480401761138) (.w4 273394968711074462 172479107038644398 217655875253900038 67920132881231398)) (.seq (.w4 218079312067758474 10593347257701150 175713393891154950 273394968640291574) (.w4 342349195474567726 39901463963701918 273433301523567446 86484868504172553))) (.seq (.seq (.w4 509405994355070966 103946165366077451 127018282710281662 167412574665248278) (.w4 427209060407251822 239043429342328822 150523024109278042 175715760198718326)) (.seq (.w4 372004782020432778 131240433397338270 171912961755385378 285072636894708378) (.seq (.w4 175992643652749678 175295454705555686 342351480401762346 222161321744339614) (.w4 131285577612995866 85933686410259449 215974073774444178 167699165043693610)))))) (.seq (.seq (.seq (.seq (.w4 415670557874918182 443080804319828138 85932325241946114 134028628580569886) (.w4 228077604802464642 135460702428798202 88739124924320962 151790095062347190)) (.seq (.w4 136026955397929722 119702239984159202 224270550091501758 224553502619670802) (.w4 226523638477691150 167689316726018934 175151757931647834 6087767650414118))) (.seq (.seq (.w4 28501980700685126 131242821396403082 235812441566812782 215968262443703898) (.w4 342349109435766838 39901463963701918 273433301523567446 409761305579294433)) (.seq (.w4 28082238033566034 135610901681213194 154464129054869978 136737669290725594) (.seq (.w4 174314965085261594 224131440475445478 217938978102778094 140250024617908518) (.w4 235812304069529790 406242713876765290 415673517107909174 441577511831058574))))) (.seq (.seq (.seq (.w4 493098780000970 332928618397761542 238064241378537490 29498146111600782) (.w4 443111988529660610 270849298566678910 242988644582108154 415674951685058822)) (.seq (.w4 218079389166147566 243034003812057646 10625682577891129 172194127411489786) (.w4 348547918921054350 154603307102841378 366975614457020434 10630896829799430))) (.seq (.seq (.w4 215405578757026818 169378166594541622 175293904143848222 348587120305313834) (.w4 151788544674833533 146307818397961954 135603269500210954 125612943702298922)) (.seq (.w4 348539020743223594 261003043132215862 174448396891790074 4574902690589978) (.seq (.w4 273387692907758426 229338590108653798 19639521955748134 167699165043692238) (.w4 78185020026852134 273430440850424942 366982344729239181 164041128435323006))))))) (.seq (.seq (.seq (.seq (.seq (.w4 225679415408400614 150804498918611222 397662356119981386 216109004197664874) (.w4 159254111719753366 170936879084014050 175994851636222842 229479473621702886)) (.seq (.w4 169384209565817126 509412024451011358 175018652607752611 236201090101744474) (.w4 51723666455206482 31173540508532738 215968262414206494 112668744505594602))) (.seq (.seq (.w4 23716983473114266 305765879503590138 225960890385111270 406251445486555806) (.w4 219909533588371598 215411411161907330 113508222735778663 23725465998003742)) (.seq (.w4 30610405877420794 243976835250848602 225820144445756186 175295454706866414) (.seq (.w4 167699165041072170 175009452787307302 319552852509961766 366975717571759258) (.w4 225960890385111270 124773582509742871 316733056995893710 88456236670718242))))) (.seq (.seq (.seq (.w4 330525863434063386 164034136372875482 224129812728844178 226523883288074478) (.w4 175010977500437130 461830254090366502 215823577701614454 124814513636317178)) (.seq (.w4 246783428543973169 112702134628843694 509401931488244169 105346135647755003) (.w4 57213527947545058 225537058779901094 124348226216728854 124392301355275110))) (.seq (.seq (.w4 82967178418267393 150803871706582478 63555373644580054 83118936933866842) (.w4 14427544683481178 59323473645600770 124769145988649866 235812441566550634)) (.seq (.w4 175012386249714082 168816019632489766 170365115671584346 225818417838490734) (.seq (.w4 218079333329999854 169378166586282870 273430440850428710 150802918539076185) (.w4 174730954177974506 169519986313734218 175012214328726386 397244709984349466)))))) (.seq (.seq (.seq (.seq (.w4 225815252539224370 175295454697560342 170370025043204138 443148976947790374) (.w4 236238034023686189 509404594197567466 292103082005267671 64952942929320494)) (.seq (.w4 443111984282404422 19639535064517002 308967495564726990 175148772815611138) (.w4 126596770361584922 366975717571763842 219907542000669550 236241465785648250))) (.seq (.seq (.w4 12316108692073466 225960890385111270 226523642760468458 172197486198592374) (.w4 171923527374144038 25556250605238414 127168920172695118 80301936396929506)) (.seq (.w4 224270404139686106 226523586926287086 171923527414649718 453955479866349787) (.seq (.w4 40323281131473174 26395110648394098 218079311773368322 175997484238570030) (.w4 14112845323513382 216109004202514590 56789983956736219 311291685814084238))))) (.seq (.seq (.seq (.w4 291268784342634789 157840973002807946 174315936015001790 411310655194203854) (.w4 55104089097963434 64823578532844242 24702021244094394 15129282146140182)) (.seq (.w4 220753581644251558 224553506864308878 226523642762696686 19356603909477238) (.w4 222161321746699146 174590169739497018 83389561768488486 40323745239872322))) (.seq (.seq (.w4 217935911492857438 174598377169688630 128192213540868950 172201162759939053) (.w4 305476054287366286 406250058422883206 293090941410937474 41595708544062298)) (.seq (.w4 291261577279646870 117450152195985590 169519986286596994 332919745229301950) (.seq (.w4 56660928763331978 211125559951774 417641097376893294 218079389172570342) (.w4 19639521955748134 284529358 0 0))))))))
def a9 : List (Nat × Nat) := [(2684,125132640806136439729446942),(1755,1582206231190608690972076152070149),(2925,42041663164562364150621041345711726650),(493,1094415466665933705987189006394),(3586,23928680069954638466012646009217359877),(96,3163225710407648204753151367375099515174195098378171457541),(3137,674375120866804327594367453334884715669293557369710690314),(1854,1416267479569109026730195776568562413126000645),(2697,2821372334213768374887872687947871517187457054),(2825,2596457943596896279683928481308677),(1955,42041034333101789895569715538801672222),(32,85408030674044014743612707106260901893),(217,699662587281768568779675350668680691572741),(1733,42041582015108445807365581160961957946),(2250,23112303046487725803630601614355054404939880513566),(886,2920981453851884578370133698945029),(800,23928700312746533898768733372420333573),(1726,1272640748392361190736268107781),(1942,4198954011125140886183420725944325),(309,520007623150398366696175083729769659432965),(3148,281787034060217344043095891805346937839621),(1590,85839489130782452877598725),(2211,37481238784526681262161978),(2922,344405803104575975607095124670322683568240),(910,2308399379864383994888351848247666578854912005),(2967,4259616578595181699960835680681782975331401800),(2170,470636274420461199027896149804871091598409183232360915002006746313616866861522949)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19356603867144681 415673487292175242 289856065581201550 14425594752076142) (.w4 305477429416370198 19356659699095530 406212899452949334 127157766369117378)) (.seq (.w4 89031388588223614 366973007329296398 51863351497921386 453955977826865914) (.w4 84521707321496254 218079311863159014 19639521955748134 175012394837152462))) (.seq (.seq (.w4 415673486934218858 107605295742957710 32160386710180702 411310431630066874) (.w4 4297087137548202 55101615482803074 63407558027973330 52145209011804730)) (.seq (.w4 69328140178620634 633763249849074 85500637663657998 219904118783019382) (.w4 215546037074073874 217655875334248502 175992819905008334 305476059429286194)))) (.seq (.seq (.seq (.w4 84842206454681146 217658061325666153 504018229496977462 68755376260055942) (.w4 154604724697109362 169519986286596994 332919745229301950 69327302715317282)) (.seq (.w4 53410634945333106 84935080665481218 84807082128902530 224553506820661738) (.w4 226523642762696686 169378166586282870 174598377173221926 128192213540868950))) (.seq (.seq (.w4 165871617884365317 62707946563380058 7248421153608418 169384209616148846) (.w4 152352611097580266 88457976179001946 154602847866917154 306181258746206502)) (.seq (.w4 146336517326704762 448466670360928173 146296621342459506 148418880883069690) (.seq (.w4 154605471832803810 150527632613904678 86770024000851858 443117353062697370) (.w4 215546462274525414 169384209565817126 174590109359477542 443162712480095834)))))) (.seq (.seq (.seq (.seq (.w4 275504579254624309 4292826533665374 55805015010513514 4855668849837506) (.w4 215399995375943686 509399925567854574 55804108503163395 31744947246006482)) (.seq (.w4 215833623957144770 358705259911387130 269030908265435433 306320484531252654) (.w4 175716125208416258 172335698123621702 169384480194631910 273387899199361830))) (.seq (.seq (.w4 443117340188944590 290178202005214070 376095102369079809 118021704989738170) (.w4 71891589993310 171915994123673538 412857290093171562 115056777330372026)) (.seq (.w4 128848570397690338 224553554154827182 175295454697036054 19215922210740266) (.seq (.w4 503606475505210222 215548407931275138 19215823470139386 295171016488060098) (.w4 4855668886012026 174313560636194822 358670797175457034 215546037073947930))))) (.seq (.seq (.seq (.w4 174590023499192314 19217309490679694 174167905485662414 150953511795535398) (.w4 172055979993669718 172478961175303030 367544293976511318 290143855336166270)) (.seq (.w4 55802545404289539 94645967365931218 215405617365198090 217657120864933870) (.w4 367536537265574606 291304101871555454 84522446211986329 37371138873987870))) (.seq (.seq (.w4 436500904446995874 165870329458133474 84458704409338 314058305946714118) (.w4 167830445017338090 431439762113368926 291257617687457390 224553506864303198)) (.seq (.w4 217938591546153338 169378166594541622 175292817549103902 43136626601302058) (.seq (.w4 415673530171462486 165859260358703246 14436078723869846 286051554274902030) (.w4 215401159068289378 19215922255697902 439316672122227071 293094811392344986))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85506912652963438 290139680404735178 443117340400747042 217938574326046298) (.w4 19639521955747894 415673487040123598 165869873226430606 139681959544955450)) (.seq (.w4 385975278427777758 150383368916108186 217938853547413694 227221991375051046) (.w4 509412024490726262 406239728898447675 216249741644601658 227257175747138242))) (.seq (.seq (.w4 439038645903898601 215968254002004870 66760124624082946 127171634552443670) (.w4 170925866521527850 56091622428184702 66930006947070170 219903951223326518)) (.seq (.w4 386113301450791470 225821080445846934 215968262414342422 19211266511411242) (.w4 415673512689472294 170936877931280526 303786587013450210 290135454023226242)))) (.seq (.seq (.seq (.w4 132378977494699102 226523840337089390 227221991375049422 140108608669028598) (.w4 172480434309632894 370215324581867046 167830445139104646 49474288997049670)) (.seq (.w4 50032669162938550 70375202291966 403142868267237790 174589516703408182) (.w4 19215823426492394 140109257086669606 175574455774679926 30898906545892902))) (.seq (.seq (.w4 172474378400241978 5713080883195430 294642515423077622 212830708500254) (.w4 59334000839688194 215968249540317930 176139621931489322 43141303681233202)) (.seq (.w4 227271405343019862 84054673139233 165870329473995514 224269906001201634) (.seq (.w4 226523630061951214 352030130459579086 343520570353067554 276619977969180625) (.w4 216249737395118370 227089344780408886 148551135655964046 305049487677137394)))))) (.seq (.seq (.seq (.seq (.w4 165859248300956606 169384218040673826 145462680533144258 176138329084990334) (.w4 174163228361568562 415674814187639590 174592480181655863 7257895652230034)) (.seq (.w4 145462680589369346 277891528893075682 87471022711182210 217655875334902562) (.w4 19224190029075150 415673486919668518 175019073653479739 250588426046997358))) (.seq (.seq (.w4 165863406045178502 55669757900428158 225813521270375818 169384209565817102) (.w4 174163958407823906 393479518417653818 50318988619220357 105482762678506322)) (.seq (.w4 406389489919663058 295478543787558442 229338624468392210 175295132574882170) (.seq (.w4 168960420842248234 175575336176391042 24284738561617446 235808172224090874) (.w4 364166031870336034 333633143352008994 7670199558275486 215546037073936594))))) (.seq (.seq (.seq (.w4 218079380574771194 247065977264870014 509412024305910638 489135685593631003) (.w4 215400536338144294 19215750457399338 418209625575490762 253547065849088398)) (.seq (.w4 215411411343837466 169378166586677298 509400281887605282 165871531840806339) (.w4 146155888106348750 45111740480164698 225818451921536234 216109004197665038))) (.seq (.seq (.w4 166575502857147254 244356206141309474 174031261035867422 165863573540118842) (.w4 295483715133189978 81987324600193882 224553553968569198 19639521955748110)) (.seq (.w4 30893195119366862 82030317360321378 175716112265458965 169522584789385390) (.seq (.w4 215826266328598810 217655875326384122 19215733092724262 88186627608656014) (.w4 297589606122066814 249663374 0 0))))))))
def a10 : List (Nat × Nat) := [(910,281787033674851561876019395630302436139013),(2548,2319511639343111808956315715083542241105551365),(2923,1551062104076796666668903694235706873666279423890654633989),(2169,234135538381611457675004281697423629361157),(2069,281787033674851552202140799340617138315269),(2231,7748197419633002113532068752949310),(607,956373010073681958298400106721070233787914033754169024517),(3148,512567628311174424582937100293),(3578,15712781880324640740955294369012291532078048223237),(2440,1272630773241464110986383466510),(2036,3635250155722100276120932995937625496308916229),(1614,281787033674851566711648873585783569899525),(2795,5753939383632991386886102096048417117888036869),(1974,13660536677316089325641633528342494786089303610848878006509573),(1801,2535541382587143275809211349606405),(172,283149327109457631048992174714016109830149),(582,85407097683197410141058450392881438725),(1904,808884388023776496670763238327549587181069769714532226632647033585672)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 215826111811624385 217655875326384122 509404405034331686 175852688132447683) (.w4 123219435739352074 176137513025867210 305757345428083378 254958087041528014)) (.seq (.w4 14567865741812002 211121276389658 7248206143225858 215552148812536078) (.w4 166567986662938618 32441307491275458 171914691760589238 67345604807036446))) (.seq (.seq (.w4 448467739871220474 215546359196492274 66922301376370730 305802923845292910) (.w4 89302474279561981 171071663515962914 236235680573104018 246927323070797930)) (.seq (.w4 26812748839461370 175011728970678286 44403156629004182 225818451921666486) (.w4 229479473623013614 175295454697691130 43143335569987626 24701054932947718)))) (.seq (.seq (.seq (.w4 167688848425944510 4721279465097498 397381315809581038 386078594923561506) (.w4 15704009111050838 4717207834525818 169384218193237994 165860446589358702)) (.seq (.w4 32440577699029198 406384871718500494 291263879476217074 168815358178431834) (.w4 14427115368553550 55104084677427202 397381315660812906 225679453883009462))) (.seq (.seq (.w4 175295136869980150 166567883769583658 397408069256021194 85789697824457941) (.w4 775785327691218 217932148899643398 114736404286085174 118431698228285946)) (.seq (.w4 25369533311690670 366411363471787914 24706028624746478 211915840618498) (.seq (.w4 298863264892682450 176138213143027822 88464925691424190 231586253793594910) (.w4 412436542217988286 48626277587556670 283246657282838710 75367345569600394)))))) (.seq (.seq (.seq (.seq (.w4 211129903024494 7248206143488002 225960890385111270 218079389164050810) (.w4 239047792982956326 52437111977349010 174590006281048962 509412024490726262)) (.seq (.w4 94658629088479327 295483676274393654 217655875193479514 31748988973683554) (.w4 175293904062065946 175012218745722922 145605534281608742 19919674082791310))) (.seq (.seq (.w4 169390252576941558 145596138281283095 459133476200189838 32445220270704158) (.w4 412999477867034766 412442536912334374 228212776039557510 225818671042866518)) (.seq (.w4 239049627126143342 175011729120104334 366422447662804518 126879787207137599) (.seq (.w4 408356761315520030 175009366755057870 45393215532765886 217655875285888470) (.w4 175301141074488870 357450721398954026 145463883056885021 44544770290684762))))) (.seq (.seq (.seq (.w4 411423540634922534 176004626775478466 43137524132031774 291259120652463582) (.w4 175012381922366298 175293869817015838 410286448299939882 375140175556839906)) (.seq (.w4 145456470064306406 163471195032693159 375141146437817218 140116837818372802) (.w4 174169284169896830 298435666349108774 14568162303873026 7395656658523018))) (.seq (.seq (.w4 406240067984761038 175295197001357290 415673487043008554 89021677964275087) (.w4 410325118868597998 166704940247879926 357415528437319014 226523840337089406)) (.seq (.w4 217655875285888534 170936877993930278 224269906092689890 406778877182154990) (.seq (.w4 148559618371424434 239049536930519270 313495454986579243 175715279100120358) (.w4 158548960767580598 127168890068341642 111406136719117578 229479370542487826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175301209975232806 174589516654778410 74381237226941990 64950357319163762) (.w4 70594237372734 42855534080893134 415105821435571482 415674814187639650)) (.seq (.w4 366977817810737471 502367835700144518 88173718209508630 224267487808783258) (.w4 218079633985706258 415110373735602470 357409494008533858 411496777600144238))) (.seq (.seq (.w4 149544780798694281 89023782368517570 103937811657198042 174306268050296890) (.w4 174169580522243322 224553506843602350 174597522468051238 175017974042006390)) (.seq (.w4 167840760624295462 366973132158210290 89016618158198030 104219286255897066) (.w4 170232190661625426 166012535566446898 225679415408400614 174306267850805966)))) (.seq (.seq (.seq (.w4 215546037026227466 217655875334248498 139788995768299046 103099953450651954) (.w4 366975889462204690 306181258746206502 234694967095300222 10779674514757690)) (.seq (.w4 26530573502187306 396950092349112338 49048541599565210 406243860447691970) (.w4 268741788384039586 112250832425134370 270581411989272718 64952942918443054))) (.seq (.seq (.w4 440730768466056066 138427717374904990 408214331332435426 274793796609053578) (.w4 138701221039776946 117166667115073050 175010492282113286 44967077122478954)) (.seq (.w4 104784405329417046 225818391848225710 169242046142290198 152634090728788862) (.seq (.w4 176138294671250126 457574210114891302 297308736595761158 289862449138964666) (.w4 71122571430254 175713427892414394 406244131154367346 126176280169745722)))))) (.seq (.seq (.seq (.seq (.w4 370499639492550274 225818641165782134 176138183077075222 380740178652114470) (.w4 134203965035450730 116612255575248302 175153140865768170 117596258293056786)) (.seq (.w4 89301812695075510 103797078167980498 176134416324561802 405399530106590078) (.w4 225820182906470546 225679415406827886 239047793178384662 99293057638798014))) (.seq (.seq (.w4 152634580092783650 140390809719739234 136029824316416510 238449024196090210) (.w4 117317192834158358 175151229605317878 46092912726322874 94088162991739678)) (.seq (.w4 174308707377158558 443536133037207078 57774695373156410 59332870807946638) (.seq (.w4 256894658798629202 81568518161373314 49892966482903046 174738328812328954) (.w4 444243197109931586 227927053352371398 175575237638953302 328845753968825062))))) (.seq (.seq (.seq (.w4 238484838847029758 135745845281886366 89300652943674194 175720063931582930) (.w4 126878730668675954 118856444716322082 158552881820144290 225820182914206838)) (.seq (.w4 168819786488289558 176138183129369202 22275134316817958 20337754625999498) (.w4 170083262737361850 331934466723483222 102108606572469390 88456219517324726))) (.seq (.seq (.w4 92687136232639162 94089902450609102 169242157764907882 415673341134704534) (.w4 285211728531916694 64108174631313210 393853867620632002 376829940110132886)) (.seq (.w4 169249515095528142 445338728346096390 22869844280280886 504482866416255726) (.seq (.w4 170927765123307574 169386876739850482 331980096670608934 122943681634832113) (.w4 135469313899311178 285052546 0 0))))))))
def a11 : List (Nat × Nat) := [(1904,4239536174791178152513602796527621),(2823,4198954008404245995665584191315973),(38,5496849953627666696472273518919685),(372,4888568327327035880287502454644794),(2603,5537523710951750397474078605025285),(535,2308399380030537454728644511239491291571142661),(2949,512569141091888523790518591505),(2934,557135587153539468341814648862),(343,911230863018535386955762737169),(2933,557135587153652067128591933470),(2901,347125402995692704893610948287662691811386),(2951,4564054729962717733911922058190907),(2665,190836766273678602602934905670608145305200009612623904),(1157,371174558794201804164631539312763952186606672066781189),(2915,2230308660044431589538165673562553359748153349),(2875,1230589476852250962780721881235),(2890,90724983316091467676669863291050418234),(2926,23294990744346779592126367643208769053014116933637),(2539,347122412090594062180106591903438717698053),(345,281787034303628548252325814654873484009477),(36,90724313919821659719472597072820183070),(2348,22198467818744699898834105938085228834258125893049172753858606),(1055,11074777537981566759044109990092846),(2909,4766878824486527511029031583080494),(3156,11249743395105690528387828678409895587792738528499659220189213),(797,39050271330198771305083188352832192543),(2677,57676459354561571299955990174963691518813111533638685086644746156179762552836),(2358,3870596108806516876817669419254222322890285955297388808989338999995973817076113866798),(2174,2559847975720965619442667623453384751429128890908299919906729774734597581887561540317496005487176674594783292)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 419058024472972529 161780450967626350 122515761182215426 88458225302440958) (.w4 313224811712162490 331934728908116522 225960890384847642 168537800285165946)) (.seq (.w4 118865653179290474 140398329982948210 390483121725023451 155871658264309382) (.w4 88739124693241278 381614413546588642 167695720483202610 174870613622065778))) (.seq (.seq (.w4 175997205055344814 74098993387908646 20348513539654054 129272693944157282) (.w4 175156645573757910 391509193810318206 89300700263164761 167129519440465670)) (.seq (.w4 136449932134004830 228077411485945090 175860951426732770 118857926583326946) (.w4 415673517108171290 124170402705772874 507160327705005838 383727958609142379)))) (.seq (.seq (.seq (.w4 174735751575044326 220185593733387090 391461326107119194 122942964523929330) (.w4 507715546721751694 162071134598794482 96619865736941354 155728038845024774)) (.seq (.w4 17954529101550470 150242098661888854 224131294400162354 94087669013747950) (.w4 175151431750062974 305053842637787850 150287999212655310 341793108781368061))) (.seq (.seq (.w4 174174953527120486 232296752997803498 384014643120378518 170222501404812146) (.w4 167693302562101846 175572888063512818 140390989831941818 169386876732510014)) (.seq (.w4 331980096670608934 42015511484633941 415675024686646446 419050009894618283) (.seq (.w4 175721262012895546 331934625554827690 175582414185500846 140390989831941818) (.w4 117133361022178154 111679786433974778 118859850601408734 134624893168298207)))))) (.seq (.seq (.seq (.seq (.w4 310685116267826598 398220281803509514 88739124897853062 123783377793913334) (.w4 154464128772017562 384851912588069330 381614692866666810 42011104657876530)) (.seq (.w4 305059739875479726 229479370542487818 94087669013746382 140390989831934646) (.w4 123325810509812586 150250271933795794 225672934134846314 94090052721645846))) (.seq (.seq (.w4 118900678637194546 174306602837155897 152634958144933170 140398329983470194) (.w4 104078530655653694 409480255806179810 168821504472581406 174025707899489211)) (.seq (.w4 87764923102462474 174879117710400626 406244079518418190 143633845005259650) (.w4 104087018558130954 89583549621800202 136167679786158562 152637084106690330)))) (.seq (.seq (.seq (.w4 175153162328281998 228634937023344314 230744264129588774 509402210443924218) (.w4 383019791222739187 44408052890013822 167701402703430898 165730863139819763)) (.seq (.w4 438754486910266822 312795890633344846 26531274017146914 305048512453084666) (.w4 46810743376905558 169382822284301162 89584370012982102 175290631277841302))) (.seq (.seq (.w4 93805124763856154 88176698990203602 230746935798993790 88739202044992122) (.w4 104218835414092682 89016618499249026 371902852531817358 225820187209175898)) (.seq (.w4 312839798263060834 174163460033423097 144751060604223502 350930239381506350) (.seq (.w4 171915676129104778 228634941317126410 175582414309628278 375256819356610086) (.w4 272694373758741490 229479327592421742 239046663548637854 122374091635888186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162486208559255578 232157892424960498 406244109583188874 152773406314932050) (.w4 256365049726044618 138137991833786782 89302203508263386 371910222723222418)) (.seq (.w4 415675149242145038 490542124536335399 787437318768122 166847490048589838) (.w4 312790526055875930 169382822284297522 406244109583194146 169521167429216082))) (.seq (.seq (.w4 175572707662571918 238486715855743646 103937343255940886 175713934718078854) (.w4 109428532042606978 371901989190172818 132368068332034318 509412024451011418)) (.seq (.w4 218307174106419 304776628184493614 19492221634021010 88174125985895106) (.w4 83387770671052942 165727049328297358 430450979148469094 104790474312060482)))) (.seq (.seq (.seq (.w4 305049934379684694 169520995622926462 68480502956757886 230744474663977866) (.w4 238485023748074778 117590438575679314 127019730160259098 88456236670978902)) (.seq (.w4 103797078182267354 152781893196909450 225960924744848078 93806876903938402) (.w4 421836787884954458 104499391233594086 166847490174686038 225818465165452334))) (.seq (.seq (.w4 228634937022028142 509412149229196122 245809330170791571 229479327592421742) (.w4 223124853723806 370531821584582430 166568016939784246 228076165202675350)) (.seq (.w4 105768670089911234 224270546066542502 93808423178016994 426649332026119002) (.seq (.w4 67921181948283499 405124201255867066 225960928992501378 430214863321640486) (.w4 29486017786873237 37801143601136794 406248511902520158 270432411938000214)))))) (.seq (.seq (.seq (.seq (.w4 241727938765988050 248338606221241306 117590348492122014 127019936338219298) (.w4 89582128043199638 104078080698026474 103937802785852310 224553502619670758)) (.seq (.w4 168968040170199414 426650925471575706 299855415112995582 211993167994182) (.w4 235666446863499266 141092160693902663 163901987899937482 409903198335865726))) (.seq (.seq (.w4 396673981920776374 26543226710070010 29203915744673794 465220779835200342) (.w4 169244021889380190 9927303811498650 263683042632074626 429180321534772378)) (.seq (.w4 9972723322400410 917720777951941 448748875566355050 229479327410762222) (.seq (.w4 166012965415235226 305202232642746510 303513886380462950 113367837421547002) (.w4 88739124698221562 89584125209283270 326581369871081682 229057106585529434))))) (.seq (.seq (.seq (.w4 415675175010769122 141094398201107206 92829393875309238 174734905844075515) (.w4 167135029930693266 165866524285014678 223778560868958 114774366054187018)) (.seq (.w4 445366481348134714 35258033084641070 224271842835365890 235537284479129838) (.w4 166006780655901226 415673499805618090 509402172030389582 220472068432890535))) (.seq (.seq (.w4 37366827855709146 267758219277046410 426658381241463062 114776638149171750) (.w4 419756403445926354 509404452474394862 168680668257616859 434108260041560970)) (.seq (.w4 110132451585630542 370215153747170038 309423817255096598 34698905709645662) (.seq (.w4 226522216849944102 83107881350927050 154322884483814138 230887157661108706) (.w4 166002790449092974 224278156430346934 2231 0))))))))
def a12 : List (Nat × Nat) := [(298,4198966403825414869722564189970477),(2615,323987863539481470155089340638526174273678),(1067,1563321318470673821373504379672903173150975138328452784154),(750,319899822737032900372655824769076435574830),(1084,581894387754779626504825856059),(777,347122412171854959115505874227387266375745),(2234,277694838264060803776932839979417118023709),(2642,5172527016560188108806478572765214),(420,2297249012914337707497971441077059436562456606),(1746,4794984204384569260329297773570325284054524046),(2632,1427417851835965919878472079457627500708102148),(3153,95792390635001803938853914259044430642403969150984198),(666,5172524540680663066470034508087326),(1764,68957880952954308708302853539300745281),(1873,6510925853459401593650028111847469),(2912,596758433676401273949966721169),(70,34231779280650780780392137854724448260),(766,230494521959152312371041853349507584694310134385958917),(681,21559446406451041802319739049777206334175536611333),(557,64158370801784516610635701455981498872419241931573965118448471403511511505445972282277892)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 229479327456767641 509404452658024362 425664590385416375 370217777914383794) (.w4 225960924822704406 174316399681018234 156575165617877038 239469017670684102)) (.seq (.w4 415673508563065198 159535905391284023 168677240748708642 303508564977586914) (.w4 232714064951708846 167550374458890706 169243742656736806 107738050041026978))) (.seq (.seq (.w4 166002790384078690 224278156430346934 141096335229529754 175959969089662814) (.w4 426379405991554674 415671094961046358 465209118683377574 88456623294323242)) (.seq (.w4 224559472619761454 174128809783007610 92819202184654678 95822590989643302) (.w4 174314754590184289 141094398377275438 424959545565720414 229479327774611686)))) (.seq (.seq (.seq (.w4 290988961746499726 509400144421920778 220471995235737611 88039775247965671) (.w4 277793302990885666 408072807951442437 86770032591311758 140388511606704586)) (.seq (.w4 175828762046436218 308118964558570050 353555325191714 291012353244200974) (.w4 64248370735161909 174034903078833143 320673298630775390 237497378644897318))) (.seq (.seq (.w4 136454655488793170 88457658366623770 97041442503723506 352163769027258) (.w4 290984174042942454 229061805185106474 166006870668417250 175433572214313626)) (.seq (.w4 150803051462462798 175477148995490678 489141221967080377 281265826835923358) (.seq (.w4 166570018021377686 170928396516105575 175431674093963966 92828827074630538) (.w4 224553506857356622 65232145958771246 419756841300072742 173992075204177446)))))) (.seq (.seq (.seq (.seq (.w4 174596242816835166 333348099300723154 12879024308162678 170925703571642806) (.w4 216108334030069738 218227067319687158 229479327593994470 219628047018824302)) (.seq (.w4 10489235861870698 175295454557177262 166575503045368446 175441676697932418) (.w4 333204053533505678 272969668169368402 89021179503258254 224553554154825918))) (.seq (.seq (.w4 238633096905955598 419753851999163074 163752661547292966 167844738761529335) (.w4 272965051080971106 415672434756495990 140672348891191934 55252844206471310)) (.seq (.w4 27091972951574066 30048173424325554 42861276295141934 37934063018555534) (.seq (.w4 174878572176289902 174458116372114574 263817157152673550 272121261780311630) (.w4 137294052142942690 465212764954761206 222723850840384066 168960420694267958))))) (.seq (.seq (.seq (.w4 237360970548714078 37084983295152902 42857432250124478 175293135377476890) (.w4 175477149183842942 174867521154395273 174027056288440798 174588064888859278)) (.seq (.w4 152076848787825158 176138333374458398 150524097553566150 224553652940511462) (.w4 237501514757380366 175289673601456730 93947361253071486 87617166571843226))) (.seq (.seq (.w4 303227562621836647 49892966482903046 168967752233591254 264804780778002978) (.w4 366947118381870630 273112703443995106 305049436154432078 168962207599766158)) (.seq (.w4 150525656704553598 107734558236808026 166005217027625734 238628492651336238) (.seq (.w4 383346419312963226 775754896978093 389781727523438594 237220237568845918) (.w4 45113076108827182 107734558236808026 166005217027625734 419756841383433098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 389823204393425442 55663628758622773 152079175224236578 383312360167117330) (.w4 89020986276776402 445368998479993270 45118260132905518 235812664892659942)) (.seq (.w4 150525656768518242 357197559957310 78449889053686 175292826136019442) (.w4 166007051238840958 438866569524096550 235392703060187146 235812901126478430))) (.seq (.seq (.w4 154574085207294430 112246782336897414 299420361580417934 82263818702138) (.w4 357197559955954 224553506860895222 166007948659988774 415675454137765782)) (.seq (.w4 79273679406575258 49049392003351970 305053872608315214 117450384456235086) (.seq (.w4 366985398392521922 374577659638649078 175012442025956202 168815972386669818) (.w4 415675175010769126 238627655189598914 235396259101874470 174034903078842143))))) (.seq (.seq (.seq (.w4 268600427995400698 170084087318523282 63980725763648794 299419008632948106) (.w4 237079547049226014 140390710794982282 94086298926650230 419762244427912034)) (.seq (.w4 105214253405805090 415669681935160146 170093780272517826 64528467237865654) (.w4 41600926574510098 92819983840514926 175999124968641178 175716103724146022))) (.seq (.seq (.w4 174308707322629110 235396259236491038 289574040914341414 26530573911144274) (.w4 50032179258001206 42855538488444298 235951555686116634 107739909807217198)) (.seq (.w4 415675355581192830 289574040914344078 235812364499891026 49891441829943858) (.seq (.w4 50032183600284402 103095528536651918 225679454011326906 63520319123435046) (.w4 65800141392024298 106757736549392862 175571706927197598 104078080997919662)))))) (.seq (.seq (.seq (.seq (.w4 175994945893370558 165723703607237046 392170227909329294 220471995189894206) (.w4 224131294454428018 166567883596175598 175292826187405962 51017784145549950)) (.seq (.w4 426650865162328042 410511615181656838 457613168256550881 410467660355018082) (.w4 169384776768755698 171360912488207202 26529989404995110 340234567477213326))) (.seq (.seq (.w4 236093908000126542 64528467049000338 64952534919088182 634072512529990) (.w4 50454391723065358 166001390127613334 175292826134188670 171360912653097598)) (.seq (.w4 509411736554898626 332923636385875955 509401080759255466 217940219571373495) (.seq (.w4 14995747524117942 425806636889248382 88454707736546046 31881566144628082) (.w4 311534836703239706 166002738805279706 226522045045610734 174022014030387850))))) (.seq (.seq (.seq (.w4 145456469865212810 226107460271018894 235677734193405058 33953029864108966) (.w4 174726762334194970 117449314924039742 406813158409311114 32452388534684766)) (.seq (.w4 175570126405566526 15556867712815350 175017316864558346 254389725588296382) (.w4 419756287291097486 226100103107123754 166571036321717378 64540823799273522))) (.seq (.seq (.w4 434391614710055274 415669531601477442 64535038666807394 404699938911782634) (.w4 32170913674760382 414688272927227966 175571711240114214 176136177295364330)) (.seq (.w4 3590191094502274 56226527283979594 219763557316624746 220184228118075502) (.seq (.w4 419756725391267962 256782447531858474 217937084062839718 307976646522247202) (.w4 286897838 0 0 0))))))))
def a13 : List (Nat × Nat) := [(680,4158389189197680650689126232088580),(314,386138600339494522147326789813059388895330197532270596),(2050,702368727420922775175265266053020580405252),(1913,85839488959628624607289355),(1973,675159432416253992397124843673591193804865),(2899,34065524302284513395311952536319672385),(2192,113648177529636450529484887),(1881,309514329482546505466190757917),(124,85739424786271136908810501660925493264),(2127,1272628657178557935862837141520),(765,40045975246273628064827661044259487773),(3015,200110126603324034048636603188080980254749),(3026,131653070714798613497259318251990772575905768872636346557777936416),(2671,200110126603324034048636603196878012809245),(557,6511079368301064856796890734657581),(747,106390194929471084095537184),(508,3579503743060112308766509256968233628022865949),(365,10749924703938246917779091592839197),(2916,1312247574655540461930488791069),(1824,5910133086230849615254790874471449939627212829),(2188,264157653209033018608139145489050924468844344063033361)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170938347900447537 140394726684562214 104087774439740114 175572905224907398) (.w4 44556091822773134 219627703407674606 175295454701361266 426650865329444898)) (.seq (.w4 273923014855693062 227647451159269786 406382205685799586 146167570507303822) (.w4 226523840337087106 73684779347778211 393856410225672202 219627574552758566))) (.seq (.seq (.w4 285255250363357286 32021341363835685 227683189627490978 20336582121292409) (.w4 310820239991571862 305057970007115598 225536925477571594 406251445534005486)) (.seq (.w4 51032735042274395 50034571554795390 39199155202622834 175860973208933038) (.w4 351355578799559146 229057106492205318 167695720529991950 152774583249081038)))) (.seq (.seq (.seq (.w4 175295862680654722 415673547156689802 161613098988809498 406775432679199298) (.w4 362902392063070598 225960890385111270 362930837670007030 174168012713045573)) (.seq (.w4 416912345974386214 331096247857387630 416664988920787878 59322185009137558) (.w4 416909730339292866 358962270551742574 416664988920787878 60870774083094922))) (.seq (.seq (.w4 443124155453520014 237783247373151362 281265805783664162 212809246771574) (.w4 85925436132243022 419762244367877782 489429542175094926 64107886598619146)) (.seq (.w4 67916792650215482 175715034502207666 60869511712941250 85925401497776174) (.seq (.w4 174168012751570138 489108912269110822 64246669876999766 55210996536903454) (.w4 14708775196098622 94655312550007506 353228721281637554 353186054962753165)))))) (.seq (.seq (.seq (.seq (.w4 84240331213181502 55802416601302562 433124987022149966 465222531709206534) (.w4 489421868190217806 353576813540546 169523499707216202 219768303508860986)) (.seq (.w4 217938728989694050 43701612369482474 358956283529463446 175712826740511486) (.w4 509412024451925910 215961678398654655 400900895696815686 65526892474866282))) (.seq (.seq (.w4 85225132739198994 465363432405927710 43701612369479870 67912626489460374) (.w4 78793355128148874 509413544926063689 303642052557712515 419762244360145518)) (.seq (.w4 30056444232309286 377531458739835582 30198183872107142 379362360347919006) (.seq (.w4 229057153782190938 229479473622751470 419753839165255206 135604359616895526) (.w4 153761051259514502 6830748356117382 332775537129100166 371758344083280746))))) (.seq (.seq (.seq (.w4 166015305776562638 224559365134681634 152071136536105674 415675071886077594) (.w4 509404426499195358 285921494238134527 165863268249702154 384855163939918690)) (.seq (.w4 92679306283918158 18653032392233766 8941922211004950 55954672927441230) (.w4 29064252044673238 351858883891426 51159642923663362 235531443331597734))) (.seq (.seq (.w4 224560868478497702 465355216343864194 509412024445638758 403006636349097391) (.w4 403049667619390106 424534640118269473 226107460390958670 171354547325047498)) (.seq (.w4 60600732659552146 154608018967803471 166710394901170838 424575047522791066) (.seq (.w4 154321570357650433 161782697191606762 95530799552600294 250305194422249453) (.w4 167692348896382230 224269923201781518 239047780288895202 102112895897800594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 443396165164797650 131669818414664338 224131341689755914 152071136258102022) (.w4 433976855307948650 40180559405681299 174734810971702078 23442243176174442)) (.seq (.w4 305057970009867542 174596049282994542 318146384745278746 225545356690791602) (.w4 171354805032917230 149960855592180362 161503168139826030 419754199892302526))) (.seq (.seq (.w4 395802534147862574 250305194419752434 167692348896382230 443398192571027214) (.w4 136026955195289950 89019757873925530 424537547923067374 232995750400297618)) (.seq (.w4 229479465031504038 168960609873636902 140252202303296042 419756910010765538) (.seq (.w4 101230278014087214 228212793465310026 366975717548568354 224272070534435226) (.w4 163614243172063506 158589208926949266 224133901586212845 395795967142861038))))) (.seq (.seq (.seq (.w4 117030186198573774 117449714178005358 148269643508290050 156293527167765546) (.w4 229479542270265818 312089398526024330 366975717597318454 152073708997122342)) (.seq (.w4 106999020380295942 126034520493859682 346153376858967082 150522375313494434) (.w4 229338577405813762 420880451986461446 152071136258101954 174163189608159934))) (.seq (.seq (.w4 95353773887401510 162204815185088810 149258950772984290 229479542270134738) (.w4 419756854232684782 83389359616143406 57219644091074878 175994039680829866)) (.seq (.w4 71061579869734 29907337349497466 305049916926395434 163616781593416554) (.seq (.w4 419756910010765538 415673499781115950 109848613205686414 168255466342257490) (.w4 256223792751779954 171633264894878306 158832819427151510 312375490734002934)))))) (.seq (.seq (.seq (.seq (.w4 406242039457188466 143486424306749786 135603278360677118 113509644265130450) (.w4 148975160585556266 366980068338110582 229057153782192394 229338633055181038)) (.seq (.w4 172197546336393594 168968199033786922 240876852162927242 174167888546442906) (.w4 174553135284689178 440023636843771338 171360298248768470 170227302907321738))) (.seq (.seq (.w4 392165439066146338 220471922231160890 170367014038613578 234820827946747450) (.w4 52148404516100666 281274953795572430 226100090120111914 52193969495027238)) (.seq (.w4 140390105336454265 221318544937683566 465501477028698270 270576525114409354) (.seq (.w4 30341051673818134 406243817502345110 59333309120851050 172197481914635034) (.w4 170930105700519830 306184149212930862 166565989384523898 311950005286802154))))) (.seq (.seq (.seq (.w4 226520163719129278 89302203620595942 509412024498588562 215682655894676131) (.w4 236236316272695826 84521127657019438 51722751479068174 509404594017600314)) (.seq (.w4 333232564900634131 383204092824335269 171913326740703481 262975507146801158) (.w4 276626313189860598 275493992096143382 57069539021888094 60874051118630350))) (.seq (.seq (.w4 74099186389727374 235102462248419818 127121663719447062 171922041270897122) (.w4 16129077856244462 167413863113494070 470134441230013294 465209363339477834)) (.seq (.w4 224553554154815978 166708672568170774 168968199033784002 509410435372363302) (.seq (.w4 406251381254817231 28223207229034038 167701402770420786 62990610350054014) (.w4 58558202 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2951,4056915244176830714159648265986107),(1704,77076658875819865335390355),(2026,2810220587357286130324629553958862914077556784),(1617,585325219835842779806266700723167812788269),(278,12038061127624929197187503013567345489796926127481789631824549789057810464),(2625,4255798031325800939978508046704256774374771728869606804643870730594085840745973275775636869611552),(2073,46773739431744408703840147908845148302881592443006),(2578,5172593867438852248059289644933267),(2961,5111662443289465978683359553232927),(2352,2810106252315847195524465723110641464349286429),(2713,2810106252315847183145065330256838715358044189),(2550,5111674835988374979728842802176031),(1563,480504624188465950073355318307617505542173),(3154,47865918250872350579780240028825467076461409312788),(2509,2854823456830360632427400465721852976333455438),(559,41874840256416767833938686835985588256),(2848,32040223973972566092611588),(214,6125782924378743936652584558108714),(363,190835213205099805969774804842426070058555973675884548),(2863,190835670270142815141423180001203170231729263344984107),(3475,22016154451040198713791776677908928762814522327045),(676,347128062019604123935281042096387209158687),(1126,42374233847203773523044161470243921951),(2076,41875712400027003850295040970001195033),(806,42374233847212538678120359835378769951),(370,1786312876361201066668252311992815045203246196598619094737752816877599),(667,77076658875805020854575249),(2216,4627706833834862744125864172359025234031149085),(1924,85405495192080131597542985875042320431),(2367,4616572796616938840228574119201115219039871023),(2722,5801133139402901295850737023107076),(122,2231297807869190701270483754663943),(371,263419047856160464109783329785606960417665688958918660),(3340,15166912363433891876050747195019187097885181635501468801916932),(446,55167099756054026146592448651205025803)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 343339468804928321 217375689055218970 174169486033365610 175158239041880574) (.w4 433976855305847318 212749058780710 96721881222546238 226528195566834054)) (.seq (.w4 224269820254289958 241020278329645294 17949344942729310 18793800100680486) (.w4 415681415780047486 316035790740953771 314342555545965450 169384566044430562))) (.seq (.seq (.w4 175293698246775678 229479452168760870 382044309788760302 490412557068376702) (.w4 68468850416878766 478122523364886034 73922429583821234 68200015542157326)) (.seq (.w4 509405972734085554 471683751727892371 54963055197234518 271425402891122830) (.w4 163048402607607534 415673517153002410 234822559186199467 336293514835991642)))) (.seq (.seq (.seq (.w4 509404538211207578 308153301581202607 634897158176990 73256106878500866) (.w4 224561057460717438 166012887866224166 465181988765500954 217650721424080946)) (.seq (.w4 158402518124827246 216952179145511822 86625300852971606 364730467899737566) (.w4 471694489511205422 224561190812595010 166012887866218870 217744306935850))) (.seq (.seq (.w4 61855897833242834 7247982873741110 6403798386542658 175581233060578842) (.w4 167701402725192578 103942281341941902 45116318766926298 224553554154820286)) (.seq (.w4 175581233240807694 465182538203082278 158409997169799726 100562276302394254) (.seq (.w4 170932459276279538 217655591811614990 72350898657318 74391756455870670) (.w4 54958184631173142 175716112525624218 73230673561202214 176135610668353406)))))) (.seq (.seq (.seq (.seq (.w4 74391756454564086 224546858099343382 166012887932932866 54963347516752794) (.w4 393060166625596290 104368317409070629 175022337910844698 79448762530072222)) (.seq (.w4 420455078423499542 216671979720356242 465213087144149042 67490792290453538) (.w4 217657159369698210 171213934399263606 152353693441526174 509412024451541198))) (.seq (.seq (.w4 279440985629165439 51722583903509050 74239027255115794 222160900748281902) (.w4 211550774790207 294916989749500050 216109193196411450 279435964772688063)) (.seq (.w4 497891943451574 41589433241906194 146159027843961710 333196121955179298) (.seq (.w4 443117357615747938 229338624465379518 169241895818957506 469571620041984910) (.w4 67636760863642454 226528186718030682 67348259243496186 509406191941135910))))) (.seq (.seq (.seq (.w4 84943988647044351 375698727476069822 174309987297862278 333211442374456386) (.w4 176001594526741538 67349689466432794 222160901066917762 104078493090124494)) (.seq (.w4 170932592699181538 234825561148954854 132226270153712895 286017642435120670) (.w4 277323222951861654 31747597573883278 175686864593029538 372748428778876906))) (.seq (.seq (.w4 92687148839412190 370074489355702166 169384458720711562 89019581768602314) (.w4 224270404142966974 415673547089844462 219773546572527758 40463585192908858)) (.seq (.w4 217696861356382 49892966741114882 377252101048436090 41449838410928142) (.seq (.w4 412858767340668146 225820182913424270 23860173476141326 94657426498193642) (.w4 102250950375445338 170932592699181538 277295611889785062 172193285790826558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55241528359820535 410614874658905122 66922387317523894 634944380405558) (.w4 50315191832870926 23861779746325898 41449838410928874 410652352357663986)) (.seq (.w4 133209190628266833 258749435118031722 31882364888092906 234552289752453794) (.w4 172197460382264870 94084275874894530 410609286876928523 51019309023041594))) (.seq (.seq (.w4 211125638999034 49892966529826818 222026073197189642 117448386980156110) (.w4 226528186718031566 172199169831932666 509401986990934250 465208281277173455)) (.seq (.w4 1623568561537026 277330795025471482 172474760737523066 169390252502355662) (.seq (.w4 44548571247481630 106191744741639322 392170326478499442 260865398166066058) (.w4 222015838528804922 49891442054082086 50032183600288542 49330029414908210))))) (.seq (.seq (.seq (.w4 168956619679925126 261573220331272334 260865664349845078 357098771131942) (.w4 49891441785111954 41448549707351418 369902034839081666 235810856559786026)) (.seq (.w4 498281127380596238 80446410713412518 169384420064829378 364529070314186) (.w4 61854162689000850 172193839568724462 49330016529613554 406240025047008134))) (.seq (.seq (.w4 102211867334087362 170926008514318726 169384420064822426 175575181632417050) (.w4 157141717622828582 101124375908522682 503919049000689358 130820355478859202)) (.seq (.w4 160515613166735658 224276387174615522 226523990665664750 144190150418043594) (.seq (.w4 238058168095910427 49752238050705422 509404495229289538 174311554961807983) (.w4 353045300283376178 373873288984726206 228634937023601274 94087303940746790)))))) (.seq (.seq (.seq (.seq (.w4 175582461553315743 92680951122166270 174449444887007134 31315008164270886) (.w4 31362085658231686 174163189834519385 176110172598643986 508278698463143478)) (.seq (.w4 174867246298642326 165721225185668378 89732576476990198 18934503307161710) (.w4 96478569939272086 149961113241988906 235537430690075386 225544214313508510))) (.seq (.seq (.w4 224553502619670758 241582970639292686 175854865556378246 509403645193949326) (.w4 143771163434717351 300970071720790790 174167952653093366 149961151832457778)) (.seq (.w4 415675059047567274 110587855310885510 124906034933207913 124944861782807218) (.seq (.w4 77907638216634737 222297234794854542 44972888586524854 67626601948362894) (.w4 67672232876378050 509400634074803861 429180832686573607 138100523551108762))))) (.seq (.seq (.seq (.w4 103379508576719310 169384454426008338 243875568355840858 103422415231988261) (.w4 138138099197092409 154320264529512914 217376977437004070 224553506864569226)) (.seq (.w4 415675175015225698 226849192713458426 174867529795710089 176145213938013062) (.w4 379367402575178010 226526979889766918 174307822559893806 224553652940511462))) (.seq (.seq (.w4 415675175015225614 234962961272869626 140531031647525402 6650970751970970) (.w4 266486668328764970 78604298870784014 234827661398315630 425627748978066330)) (.seq (.w4 38080569631116310 172335453509718706 277187850041365238 370222480944206098) (.seq (.w4 88739704545284442 148975160550035214 226521589781047486 350372610997949302) (.w4 166714212933117218 36843236765795350 0 0))))))))
def a15 : List (Nat × Nat) := [(1706,2687565130792857034472725707397046850709184516),(2233,3310569042799176822146297393404803556466287858636690939910),(486,1918034247034407086739214982692662462954971147),(14,5537692070798864330838312351301680),(484,39879375454555630563481230248589393951),(2282,2893686851827025622895316643673046278026194982907723382808),(299,326697991687161396832945624086603586863121),(2189,326695499404951709719335595352769192665102),(45,82209907559650139142496270),(579,326704305925816800728276886392262755491854),(2792,4868370100666894069395769006366734),(479,325344340688914893825780952221334068527121),(527,502275551091161555582517794929738292273158),(2095,212353977310131278416230101010428043771909),(2367,2308406192822476390470426659878288832197697551),(903,1356859058480240806087300997267),(2629,12756615576855029935920942435968052845356219685494696326725649),(1853,1427420576420664859749790245156199197858570257),(2917,240219718036136835228919317938929671501933041510776861),(947,309810489525288436145539330992324565111930425606250528),(294,18910463531606379781229190629758662512616887549969),(2694,105325048290355325726727614591142983100627074849008761173061664828),(1691,1873406893681429277148353226315504653403684876),(999,328070088908628476825743195321100344500257),(222,4624884610081521212752849558413345),(2884,596755108650782009792849387553),(785,4888637656503187273447780437729313),(887,435594664111360102785616099200139906220080),(319,931037908627803449245911679032),(480,61149356079631455015438318548197703725),(521,112434418212679907870744621),(433,945848455117659971675516264510),(1732,39549279508156750932967135282971394078),(734,155350657462062654653865991),(261,86991619618243539882381501837584378308879492713467399125840612269222899637661086441579411320483603271629518002238005507757555719)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 224553652939064341 61854639539951994 167836750084381206 174445085709893830) (.w4 32445353474458514 509406531415780902 272543379762480151 31748701147439746)) (.seq (.w4 256215601964061478 99012553370702150 225538892596185554 228634945613404398) (.w4 415673482747255162 174585797210704639 259744360037681654 89302654521510998))) (.seq (.seq (.w4 310822481916004834 174024926076934598 38633641159365478 224553545512845954) (.w4 167842140263356694 50138420802558602 36382150455396546 168956379161363606)) (.seq (.w4 268281862819748374 231871925144460742 2337017662773702 174729313503220566) (.w4 353467542837330874 111264849493037930 114915004771928594 155174872827105038)))) (.seq (.seq (.seq (.w4 232156105784627494 225538738055092674 415675067636193510 175958156613456494) (.w4 276351439512216634 165718571058934038 633342689741006 415669681585456542)) (.seq (.w4 41593083935265434 379363218362448014 224266547092722574 77874593977800942) (.w4 76181410329205338 143918017024566966 5847381365686598 234827081520976486))) (.seq (.seq (.w4 386120448585964046 410468094148291606 51019760022264410 40463606355265666) (.w4 211125560607422 50033716903215106 168538208265504138 175570607445054106)) (.seq (.w4 509400608422309414 298442844591392159 215405316758122802 83246669231366162) (.seq (.w4 169378836553608742 265749902544799962 34130097360023914 297453738963710230) (.w4 174732801096360030 281124827606097326 51863467492846870 76631568858809742)))))) (.seq (.seq (.seq (.seq (.w4 410184785127082202 166006763243774394 169378836538921734 415673521592537322) (.w4 402310283856820366 68898261438242922 83810899056603506 72368116402378)) (.seq (.w4 59332969961947154 276765328338656614 170929087764303026 50596306053305190) (.w4 169389144701997950 6971618942718726 175852761026072766 117832676274548262))) (.seq (.seq (.w4 111679382564572942 229058678509736158 174591857458092258 431297443098766886) (.w4 175997604395157182 281128499703910942 166564087068702594 415673530048649454)) (.seq (.w4 428869723905004322 85218501261985354 79742435217965058 235396546941093566) (.seq (.w4 415673530220091942 64536669368465550 281124673137606674 320816084879086470) (.w4 229337108425673058 172338412853729658 159397890911306982 302343496353124878))))) (.seq (.seq (.seq (.w4 89302809109143390 278030874743612266 228633300716556818 226529385144719734) (.w4 160973413749952850 41731244549148473 433969364810535818 44126462012103382)) (.seq (.w4 275786294900757334 229479465031768358 111399063033810022 415673534515064090) (.w4 388650042373607903 135603338232400986 225539236217688542 175019876664416530))) (.seq (.seq (.w4 226525403837697118 111682200167454958 415673534332874010 14436495692173791) (.w4 11188675864100866 174734652459914070 165862413635104778 90145739620166438)) (.seq (.w4 89019160877272330 123641661058910682 174870377683684778 399488718893552094) (.seq (.w4 227790567848877726 224131440474003750 229479370543536366 174310571414458990) (.w4 167412416077705262 406242159767260262 268433767478537766 224131294345628310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117026118754929303 174130355721935582 84520272887357970 132226918479500138) (.w4 433969364817874630 140813030774746778 506166561473925922 241864750559986690)) (.seq (.w4 268496240736801490 163186928377467781 260165610448294794 638659606939982) (.w4 268462074456775414 249181055492105438 127020438801419438 135612430689569622))) (.seq (.seq (.w4 90427222965291482 172335771167165718 399494547027724938 166006763293841682) (.w4 419762802713760610 169525350996185278 175715051489925450 431267041505652262)) (.seq (.w4 44132595324879222 332045561731941526 41035618799914682 469582748148368374) (.seq (.w4 174726852642542422 107599150795394206 388659890727752330 90708908383735242) (.w4 155165789014920022 140813215443259686 224553502618491202 174590216949797486))))) (.seq (.seq (.seq (.w4 433969364880136738 227834355296448154 281124642706097757 352443013939401410) (.w4 278031647886217678 230886852804678190 421588824155986646 175860066764262302)) (.seq (.w4 41593260173103662 169800937351480470 279583561219248866 49893198470647994) (.w4 459299372375544714 175571681079658914 429184333160847634 419762802713762338))) (.seq (.seq (.w4 509412024451011470 421442706392257411 419762802713758634 345980793489920854) (.w4 306917244418992510 448602262403614089 158401213686547718 174592806599210050)) (.seq (.w4 167412364252351814 2330352843954954 224553506855911970 217655608975626946) (.seq (.w4 230751797507725350 242611791226280390 431854501289330057 217655681878131778) (.w4 112992564453382182 236094333155220785 13722350034419718 89725459589431526)))))) (.seq (.seq (.seq (.seq (.w4 363598748039718538 224553502568940802 42579732549545510 383872255499665918) (.w4 278313702878289634 103797224244055130 155168249987272462 430313845136495206)) (.seq (.w4 141245568180891578 170088657214180686 508564795071077494 373735442142271942) (.w4 135886260666702458 114915004763540886 229338714659559698 167553179287230842))) (.seq (.seq (.w4 150664482934035206 154427670154908534 150662941023734234 314588164331344434) (.w4 238483082201338246 228634902662421386 265610234184931706 44405304336124274)) (.seq (.w4 315468421104341734 268178683682302622 139403959098612854 88457018358959958) (.seq (.w4 315186319042087386 168962198904969630 217514871505627342 239043171736032118) (.w4 153761077044384410 419753847686499622 140577112516145198 140533458221210505))))) (.seq (.seq (.seq (.w4 239049627128633582 155422616525942426 121961517142052238 228634945613271910) (.w4 174984367181076858 415675067637763590 83535703371451791 65233820865331214)) (.seq (.w4 217370719819346290 493687470451922982 172484227073650265 509405981656160494) (.w4 65234233259636779 236096038450568534 417548489414873882 237072309931804437))) (.seq (.seq (.w4 445377635378207318 264201412215771882 70375605995838 64256488240384046) (.w4 59046014397263450 63797331946309138 64535347734452818 83809176463672766)) (.seq (.w4 421264457494497594 1763636365693574 89021724962394142 121954378860800618) (.seq (.w4 41870676621857638 82692270379963066 225960920314096706 232010948771912054) (.w4 41909803626600902 0 0 0))))))))
def a16 : List (Nat × Nat) := [(261,5731597803386848672282045986845925667147751431),(160,328071086174436184411582975861493730844721),(238,3691715480161882611279014985465863),(2511,71121730205452362100438299479398023306),(258,99153150504173096499679819424493310831956838892636671420672385031),(2695,4888573283621144460695078078767163),(1686,113648177205362982096920632),(544,47318423907966350918496697969799574757915719106589),(49,13694507211212557194751374510857964682134081002634035667828490160836943889),(1079,328070421641562976492107075558561027350574),(600,2832499567445828037213675253808233117852852256),(974,15460778008776687023112293968061358669866496971261306334625101288057339921),(677,11115332453365438990300848504045614),(674,129968048797064443188207662),(1618,172873814812794005084954618467671482291159534139605009),(269,31425853496085538910550691704364271913774705205280),(1248,12756486919821014239534395659203818548126894612952177531158545),(2994,40047780578826568664906540962894970908),(2180,691528879322095463982264564015239867375763),(802,2981704874150103917625771164958751),(805,90060328760812882801929207745699012637),(1092,2821372339364932543889834838408173558288244765),(793,321264774303139255462608650408931466903699),(3083,2687546084452539773126607841355929689256091677),(2906,10142284361710831315415877815525428),(867,133595527340276669557661754),(3507,343038523766656434959215188973319883284509),(3594,33233681765400054728006268611905970182),(2966,2596457946922143435564086167298055),(456,21269798120546635782316518632982118406),(1877,174245343343134344904999560496879558426683),(458,7727915002472530971772771942072326),(297,47249380743466934461558530375620409640478211240633343627369164987925238494160938109853702)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238627706721338533 465212932665842042 59046156031039530 41920133179052750) (.w4 236235113592588053 121989417138194206 102250215683722045 229338714659690762)) (.seq (.w4 122513287462685531 172056727127919074 415673487095699906 64389662291693599) (.w4 174586802228759338 376550389482855850 176143233903299854 421018620998388202))) (.seq (.seq (.w4 175152234636839214 174170323549366890 423140468066561306 212749118157202) (.w4 64529416326679946 172064265133557218 217375693089477354 248056602883065486)) (.seq (.w4 238627706721342202 224553665774694238 452648565526172362 509405972839336254) (.w4 223282299753235623 171353142747138342 88465173391448234 383021388950342562)))) (.seq (.seq (.seq (.w4 60592864050880782 238625726687159578 141421537446276958 174027228046887665) (.w4 166844896046293234 398781621383664422 419191937104945322 172064264910477578)) (.seq (.w4 171360912488207082 22871510507524810 332916777179612778 294262449632778274) (.w4 281827870569993053 380770340816096750 243270059741881594 63404186427130142))) (.seq (.seq (.w4 165723591806490890 281798524500382550 171350961148461942 215686980669610026) (.w4 74527386200553614 141372755181769434 294217064703660898 3448328343332086)) (.seq (.w4 633329487644470 83811723378753550 256354977941621066 139827039367278306) (.seq (.w4 89300966574985050 174165762525563362 217655724959673894 232007418203543586) (.w4 228633266302032326 171360912488209034 215685365811845498 66078207194241586)))))) (.seq (.seq (.seq (.seq (.w4 52988942118750254 63379904074814054 13058601156804978 60592864238441305) (.w4 332916966110602522 83105489073931890 103797636757915130 114774932971915746)) (.seq (.w4 229334608570813606 232153567511643790 239049601305090954 235951564135012730) (.w4 213354709452574 172480468660454566 217374301778811902 426652978115577362))) (.seq (.seq (.w4 2616041344799494 110376853566860990 125470208993332306 30756263116614026) (.w4 232153558914898150 171360912488207202 174024139910524454 70170430866920306)) (.seq (.w4 172486189508662114 415681020486942794 170933249694303762 426652978288859490) (.seq (.w4 169243682581320454 64112559683088806 41869409296779094 421066926575519202) (.w4 174163580651770705 175148755713987366 345452957796478234 54689199574550474))))) (.seq (.seq (.seq (.w4 228633266302032042 171360912488209034 52992829273086330 509401587579029278) (.w4 40040844125444451 285345607941555898 40463752385602806 398642953785769986)) (.seq (.w4 223286847993484174 127867513746687938 415675170669801626 171360912488207130) (.w4 33150879071279138 167695393970652494 216163948632418 509411736574559398))) (.seq (.seq (.w4 130679888397638007 103935857151258986 263120423390741734 174314728810677374) (.w4 337011203802994834 223566875481016634 415675067492538570 171360912488207130)) (.seq (.w4 421023173809079950 19497225388364390 213062641065330 226004767610045606) (.seq (.w4 371914354579936105 335322354106700634 77340573625288998 313924556571093790) (.w4 265221723256985878 415675063287611946 59046658640778010 50039377829889554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94085259442456350 216163948632418 171360912315319462 83951553802254478) (.w4 129830446987149334 229339831303085898 238633096846970146 59046018691575646)) (.seq (.w4 73678091842029074 216163948632418 229379319119545510 175148412026298157) (.w4 172481701323935326 238633097070713206 447195038003441502 421022830041305882))) (.seq (.seq (.w4 144902379559172238 146166286297664338 49052106393064282 20759597970031214) (.w4 176135490047901710 73255995348162770 224270343832148722 170367980460775650)) (.seq (.w4 50033845760104486 2608756761757526 229346166378269298 228640735241376458) (.w4 41869409382510270 509404568622138850 101968732383123683 117173599465025483)))) (.seq (.seq (.seq (.w4 176146102916549778 72350933923194 175016062601070906 224129795411872718) (.w4 472807671747253078 228633167500350106 224270245221969598 238625610951497966)) (.seq (.w4 59044541222825822 52988942118753018 52707822937553038 494305688888566) (.w4 169239366003392514 117131329589942306 94094674332027346 174597574013424490))) (.seq (.seq (.w4 426655005513033170 175047416197223146 238201083216596213 217656407940345066) (.w4 117166654305410898 91834263135755455 182051210503328722 301816824611541914)) (.seq (.w4 229620236884843710 192742685485502418 238907051444082730 187255053330320087) (.seq (.w4 177123770704532646 134901918591291114 410992476468876010 186271638729734126) (.w4 97606991004373830 125329432849616130 173286012328684178 360362438701948166)))))) (.seq (.seq (.seq (.seq (.w4 165158820659794510 88456236713970366 142782530723973602 175010045551911854) (.w4 31600717992366878 473375767165342370 302663461346546306 43422607001322042)) (.seq (.w4 356282099330516166 387807331050522774 83530222709442314 221457200558976630) (.w4 57774695396081674 213097349186110 472821647824982750 170369930386677858))) (.seq (.seq (.w4 192746628377029266 59044627225319466 496594892739908358 221501168090941342) (.w4 465209728846472125 217662227842406550 68611327514579658 221501168014657042)) (.seq (.w4 465211489425371537 217374215665691282 8243439385557134 20055094392979734) (.seq (.w4 63132860359456090 77337614302381846 348959927666811618 268890467282388930) (.w4 172058213294084842 54681743412627086 268929701715970482 318853680138888333))))) (.seq (.seq (.seq (.w4 422745395608230526 184864367159219401 167842355027447542 39478031639447578) (.w4 337427068315439794 70383784364134 82966387965756626 52708626832886062)) (.seq (.w4 63829645789434590 166281924478304542 217375693288837866 345445394451077158) (.w4 134898774796210938 66078851635940426 211421931439902 472814792720331554))) (.seq (.seq (.w4 221598346081931978 68611194249353386 19120659884607118 370634698917741113) (.w4 20020512395430110 223704761074779334 56928329122383346 217369632751297782)) (.seq (.w4 20198383377388314 221598376357068806 169238498405976498 509401141047138474) (.seq (.w4 176840470602088991 176701317716448150 125471291411829663 89733486000446214) (.w4 3830209254462 0 0 0))))))))
def a17 : List (Nat × Nat) := [(866,10547169937380113160701439870828550),(726,91057229433145657268191245259034558492),(1031,311735870621568389770736887779182607048732),(376,2981831162169953923236030321369094),(297,19111403389840043507719),(1602,275402631211539452409777373278987881549764450798641159),(92,32156894346946704075969611219325040412232188665869),(3058,1337042949801281506094605238300),(2953,24427160880496262539149560392656060429),(594,943342954880606974684781191180),(1839,89395410469825687600488258926581227566),(890,14908628191053542166099929595804432081643766420987252821194456190444437528),(1573,37783101304552712051204108),(1574,21269838685364936206771170523400470534),(1910,1287493794771383130750570979284863790621829523165859223965470839406600),(3003,699691000341544188910507832368994919645224),(135,49329783852953430144074832742918963609502449123340),(1255,6021478907249189097984748352882747317718155288),(1729,4995714045719733806131788541173032669938090024),(891,404098628462582387853870955421060492932781427669663768)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 243410938688377657 47088932775859102 167830419477568346 77337618597480474) (.w4 75655340125390426 43700315131805710 82685806341981694 52708627128190450)) (.seq (.w4 63125958347657950 383444486099765002 171353142872709154 294779885919738394) (.w4 134898774566175770 66078851635940426 211421931439902 472814792720331554))) (.seq (.seq (.w4 221598346081931978 68611194249353386 19120659884607118 184864255168426117) (.w4 383444486248403770 186842293858243719 184866119426839706 422705512652805022)) (.seq (.w4 58059335724500590 77619076322625562 43700315291715734 63404186632914422) (.seq (.w4 60589123049031990 169942125728704806 172058213448487658 36952586721235718) (.w4 268882349620266602 20197785998133622 83682492107915558 234684926971025970))))) (.seq (.seq (.seq (.w4 87334391336737302 221452239729788434 63098480637706782 16717775859548634) (.w4 223423294719337185 494228379080918 57222689260766802 16679945888405538)) (.seq (.w4 460563437144965662 169238923750218290 54679179459500202 53950543894611598) (.w4 223433465179734030 422716881349969650 217380752420962778 66078207194239750))) (.seq (.seq (.w4 221598376357068806 169238498405976498 509401141047138474 292945101409518111) (.w4 82966383660959234 313921781950253358 171353142872709154 460563437146802506)) (.seq (.w4 509406118865602462 106048951074333403 178669439231495111 401177602987070466) (.seq (.w4 321766583761175866 180221636291669658 77056001971389314 43700315203766430) (.w4 79879835515029814 416241281867256542 53972828932212294 282114929342350838)))))) (.seq (.seq (.seq (.seq (.w4 171349986029408970 87336607492670994 57214880803260046 77344837459884174) (.w4 53557441377798454 166846227386799106 234966487565402654 170936222045116954)) (.seq (.w4 64107384121657674 313920132903665670 68616305385478706 59041045041191062) (.w4 85077535084230798 79870159186757110 509405972836718806 142505956464957655))) (.seq (.seq (.w4 423836264707625078 188802761902042895 238203922246997102 88319416289406186) (.w4 169245439291493634 301820818927560595 423841823355507506 72977612696263514)) (.seq (.w4 416241320282757954 170367821396903682 54681743551179410 169245439291493634) (.seq (.w4 301961439371442318 180114330660836386 188804849011991497 238213624591094894) (.w4 217656408031177962 303082345240660430 340635332798390098 426651015430216826))))) (.seq (.seq (.seq (.w4 103801416170027038 169245439291493910 174869200817523591 176143362807636446) (.w4 131102731425263454 356430035318019182 356458038592872870 426656573232845853)) (.seq (.w4 171212276362194058 245518775531405746 77337618597480046 103794407003326138) (.w4 169949766562160090 494305692689654 53552252899491842 171356501537008274))) (.seq (.seq (.w4 472814767091161622 10353201362314842 66078207174836798 169250885027957110) (.w4 313916279929768246 88458362715049218 223704761191170590 222160888014637386)) (.seq (.w4 59041045166098866 19120659838601118 170227084099913429 77337197677707738) (.seq (.w4 19076747981824738 234686932439081690 61995479957976190 213706896770846) (.w4 223704769781642018 222160888014637386 68611194374261170 73691620948379278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221598376357068806 54678608077591242 509406097440049586 436781155272525655) (.w4 52572279043859162 235385586479477518 54679179459495766 59044627120198378)) (.seq (.w4 238164684812257182 88316646138254334 169245439211935078 191904823348204543) (.w4 89583953614017550 401174940105511838 141653718918040034 170370248277567390))) (.seq (.seq (.w4 169383449350974098 217657717843887622 246400867310440386 441714655373628365) (.w4 179209472414660674 307732613884879682 141659800591735494 31468828565250498)) (.seq (.w4 282114177524634274 141936868760687310 166002708933185826 180076315878303346) (.seq (.w4 383445929410499946 101372059175424714 309385558903033874 178529135615484114) (.w4 170367052705633238 179269085356436114 178108735495541705 307165038283012162))))) (.seq (.seq (.seq (.w4 192740190277931666 151086403478300274 88456623221837846 339389065356317694) (.w4 77058922433286790 404983957578123422 436781318481324326 167556589506073322)) (.seq (.w4 192894761647543066 20196106611261470 57774197145666142 235538242043315998) (.w4 70444337952143222 455793712852053926 23997784083733070 166423735849261270))) (.seq (.seq (.w4 60451937890140482 72093483599502 496593832094664182 235390082915177162) (.w4 509405981488526246 302278164226410091 329299147947976690 187958547191113593)) (.seq (.w4 191760306283418882 329264633584489594 88457628298187042 172335728189314046) (.seq (.w4 503220798876616298 171214385561417690 332916566824781494 72093235885942) (.w4 170934284596872694 52572278930879398 235670093294679842 217375693288839714)))))) (.seq (.seq (.seq (.seq (.w4 172056744475301926 509401007760803470 20337750351316895 24559547646055058) (.w4 176239515181978270 106084118266448846 446033624083268829 186236009057817254)) (.seq (.w4 174872009544375442 235285075415340218 235672103499406133 163611339690383903) (.w4 80152036628992706 64957126346093022 249846673734829934 76179146802401822))) (.seq (.seq (.w4 298724439469921038 509404581179098186 96624650426553107 114914858711714254) (.w4 466160442125257918 217934159370466198 509401321432625522 170930866198185947)) (.seq (.w4 271322239059828254 27104247968106313 167558951775309750 423459463942706538) (.seq (.w4 42996275520154701 143637993678471939 373450041432279810 97324386362919414) (.w4 279865023455333071 50876823282592810 88209911692199706 108899198686661877))))) (.seq (.seq (.seq (.w4 192358831321322717 184754411336045697 4729221122556029 505630568724622) (.w4 397800397157898802 460540387543947318 509405981271990090 99997398105628491)) (.seq (.w4 279894491177882266 223991282810035869 248092161131747562 406112430196337413) (.w4 259604481443177758 164183936192681254 169522992841298470 493920030455436574))) (.seq (.seq (.w4 223988795813463242 190634157308975334 192887928506227206 509399904258299946) (.w4 32158737514268315 388656781253083138 298158092230657262 18508794509073286)) (.seq (.w4 150664702122726042 114917367115094738 154322034057349974 136734795840424402) (.seq (.w4 88739133308340706 135610515185143046 150104101433707798 234403584906566078) (.w4 217656412213942806 298127131253615582 190221788866612830 4823))))))))
def a18 : List (Nat × Nat) := [(118,106390194929469984315408415),(1589,2535605766351068153746243243843596),(2153,2423069656137547977),(3011,495224680402058650814096048144),(388,4612194978516762468364),(1279,732326537954663095960781974596868949393436),(2147,131952334995520),(487,4612122911027119890444),(1188,732891937283812659437806755848),(231,27771898761389531305469582282375387146195354910734),(753,60453412149063034926727184),(311,95509714830349899919687708),(1193,168229171789875),(1671,8634058111275495768071),(933,1109271353112901100542233084080),(569,1272640747765122342186733920298),(1159,1228113597179661695888326467696),(1220,62481301740033547583823710459603107893),(627,1062215424343459813940010254474),(502,155351579965908872193220613),(1927,10425757768172566791817247251841029),(3008,2819534742000372692796394044784685),(192,792319408243907378657651695647),(691,23112760237626586152329721027967051596661451358232),(626,85739749267682059910321510571430903825),(773,1064700371623995167579932049454),(1366,623996740580183130548031987773),(1312,60453153980243535924305981),(1335,5731528376145694228757078124075919157691023370),(2826,344186021159758365271534305328),(2002,5776170694777485856126835986337766150991118346),(1988,1341988665181696973108275290251),(1762,70730646976663691544035467),(422,13693914089506096402040955982357711828055304266443359125624817530767024142),(2315,177315219756465715440641997615263807629533345042760497912835465230),(1205,1826628545300580159581046369960244683779683579558707288780534536568849)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 325890498544473333 395126316258890566 88739584388829850 117279458717011206) (.w4 131669019520076250 70444569854807646 432149003368605666 188668646938707470)) (.seq (.w4 170647608548470458 235390306399097450 173461830046521338 234405478958176298) (.w4 49439251980814946 177264666972719502 329120296712081086 35256263809901026))) (.seq (.seq (.w4 185011628297748686 128708395534062798 135891144117392058 111544473393892182) (.w4 215968533006062186 173459519343499314 178809854604020322 234405478958176298)) (.seq (.w4 388622066410525374 110833527576661154 232158351282376998 108453531534825914) (.w4 501382982530044666 400196361932833682 7249056799719618 185011628339036162)))) (.seq (.seq (.seq (.w4 223987640586015950 217938591500018798 180355656554452238 217653379908831862) (.w4 90290252267459946 141629311945215054 259739983481999294 462788995866365894)) (.seq (.w4 169518307014415138 32158724838850766 190077842913301570 293231781957799142) (.w4 136030060533324222 167551478245034466 165862534093936862 189650356405344498))) (.seq (.seq (.w4 94229252471731282 192887370045002562 110833527519648298 115443424622481702) (.w4 150100691349212942 114637769044990586 111541295185074522 18521361593342194)) (.seq (.w4 93525354647065606 234405478958176298 190034293450805034 85362546027209438) (.seq (.w4 236650097549976714 56792749890280002 18512166201798650 241721788222483514) (.w4 394991604618435218 114213052523289482 225114674508667114 218079389182662898)))))) (.seq (.seq (.seq (.seq (.w4 217655819376464902 93527214499632490 115058125997018374 89583953392765410) (.w4 509404452482780958 32173812785122503 169953705207730898 170933249710300710)) (.seq (.w4 18519192624765782 165867825396914398 173461830046521890 234405478958176298) (.w4 509402850397456994 187403079139499559 127863957804225814 420881216636784226))) (.seq (.seq (.w4 235393463097695782 173461830046521338 234405478958176298 883121986144866) (.w4 476611827359098486 224415968980960782 173465545244614562 234405478958176298)) (.seq (.w4 148835123202297798 239331667893008526 474783103298905274 367536515657705046) (.w4 115058491063997162 136166236634026190 224272023356772122 180362279109599138)))) (.seq (.seq (.seq (.w4 192887370119449206 509402193326185002 172337858588741403 186127478356913106) (.w4 221735952443446554 84947274324710606 7249846813655518 31736512251638966)) (.seq (.w4 235529248687194638 94229252657453050 235670810706383682 509404491002485254) (.w4 476609654268534151 131660489490371866 165871974302164106 94229252655618598))) (.seq (.seq (.w4 235670810706383682 403615477952223750 244672654172172665 422564315229913794) (.w4 314069889473776002 171071015018894614 169525518396887310 190067852842706534)) (.seq (.w4 217939188565217890 241724008721225782 192887370125869582 509411629369334314) (.seq (.w4 329119605266482899 7256504423879378 132369326919450626 217938591500018798) (.w4 173471270233903878 192887370125871714 509402214801021482 153620228163673859))))))) (.seq (.seq (.seq (.seq (.seq (.w4 409340158389983390 61444195428938986 18515095319549210 241725662281280718) (.w4 229760970087144146 225114674399484250 180361742285347366 192887370119449206)) (.seq (.w4 117307550768241194 136595282455499046 279344275806951646 279297044106776345) (.w4 187395893770389978 402720333682121822 31738294398424026 494493447098276694))) (.seq (.seq (.w4 224975745090659438 18521361593342194 93525354647065606 234405478958176298) (.w4 279297695882655886 150663413669334811 354312084025054486 217657382866459142)) (.seq (.w4 367727418553996650 186128053622082985 424258229131618402 177268919075415766) (.w4 251993713730722722 58204995382487906 59883808148630722 16959088547135898)))) (.seq (.seq (.seq (.w4 187404165837684738 224267053906995410 165867739594299626 215968533006063870) (.w4 239331145045055486 246227208982305502 88738690912423106 230610664829423386)) (.seq (.w4 180355656554452238 217653379908831862 94512376918119786 87194400005666958) (.w4 185000603162706190 168677842078077870 390766735778188234 234399642293441498))) (.seq (.seq (.w4 224694265874162798 168962005730138110 117836425401666754 295628120308649742) (.w4 204286264807067314 204012211618526790 203160210365023418 202316202045934578)) (.seq (.w4 201471811474757142 200627416608609850 445656069643899866 201612591845676238) (.seq (.w4 203301493313181294 205131132202981022 205975591520638670 207664492895344362) (.w4 209775606761854750 211886742103856990 213294164233492370 214138176848074294)))))) (.seq (.seq (.seq (.seq (.w4 399630641753167802 10205226895094510 25123666795233698 329121168661480038) (.w4 492591946733294 236370276212999058 56930047111664338 210623811471353430)) (.seq (.w4 88738493343927674 165589945209261850 215265378131056354 225114674399485778) (.w4 217938600154831106 241724008787023614 212731897204774718 198798675384408474))) (.seq (.seq (.w4 197531101667726854 196123688128419302 195561335206385086 194294040648291754) (.w4 193449594271111162 332639889348040050 189650614298417382 94229252471731282)) (.seq (.w4 217653409899156290 509406492589626730 70440498282279267 481257641957731306) (.w4 182471400102759790 265927107170082434 88738875648188162 294355585873938930)))) (.seq (.seq (.seq (.w4 42855860303369354 366418106321146554 69315246703449294 21183584382550770) (.w4 70375187349514 7388960811321034 6836306329665742 189657339958985606)) (.seq (.w4 167698731108873298 224971759416185450 217938591564896498 217655819376464902) (.w4 93527214499632490 230042436476148434 146730386560497806 363741031637002442))) (.seq (.seq (.w4 189645915300762906 54550158879565414 188670919265550866 223990686011174586) (.w4 225114674506045674 180361682174020222 192887370119449206 230882703870990890)) (.seq (.w4 509406376631409298 167833606126213855 367536515907925074 492815695946890) (.seq (.w4 135892204834850386 242008206769722078 224272023357561242 94510285312304238) (.w4 180361742285347362 225413750 0 0))))))))
def a19 : List (Nat × Nat) := [(2315,21644924286677943779375243849519507768486314431051155567656974),(2843,49693352923709793814300494455154033006457481977921),(2083,90392392363417436714022402414152384624),(814,49693620535375099954279809552833291277343352545345),(2867,4178681518341610967661467591630912),(1749,34231758998249943575259187653047345217),(1719,2576013774075944129029963053153759300369391621)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 192887370183283521 509402193326185002 293230102845889247 114914867303091278) (.w4 31741872424296994 94512093439394706 189646619726125298 56970583176190470)) (.seq (.w4 168686092811310041 307444550235655354 14576867956300030 56928522352525318) (.w4 242005625431464842 165865720742098002 93525354576553070 235670810706383878))) (.seq (.seq (.w4 114681414359390726 70452970791702793 444522082304069934 163900781840634326) (.w4 215968541540951150 93525354762410034 232012825728193806 94512608786062218)) (.seq (.w4 192887370176206030 25802122805582378 329127435056388306 168675187777940370) (.w4 183321760776000790 399765645339200698 7248206136147974 248051560546907182)))) (.seq (.seq (.seq (.w4 167698731320939258 217938600136610410 18521361642100790 217655819376464902) (.w4 93527214499632490 441817675912907390 86348249851171222 463801761101976354)) (.seq (.w4 168681587481051774 366418106592466198 23017938988373198 26531131888436630) (.w4 276908578238704738 211129855311882 7534641959206914 7248206143488218))) (.seq (.seq (.w4 345313916922696770 115760112598450370 189651279760395558 224272023151916114) (.w4 165864247743030382 215968863718541950 180361746582149122 192887370119449206)) (.seq (.w4 242000965451061802 161923416451823758 163616867338359074 504340359578196682) (.seq (.w4 170930904500870846 476618059374072542 18649381945815034 420881216706126986) (.w4 282115139647245530 235531370183463530 173461830046521338 234405478958176298)))))) (.seq (.seq (.seq (.seq (.w4 235574916994239074 367543465041535321 352073912624266 275780325044848446) (.w4 242005299067427114 215968318216147778 224412760842507626 165867739594299910)) (.seq (.w4 509402193195633278 88458221145856555 54820827578176798 152216490790032082) (.w4 186271887673461770 357652834233526 31741455479145738 65236947631408018))) (.seq (.seq (.w4 167703052272086162 224694265874158186 18519038042117482 235670432633656134) (.w4 509402223260408326 88458221138247895 234404095908193326 406103032906025995)) (.seq (.w4 349245272443009058 224265709590610374 17141942652441610 350512438056915933) (.seq (.w4 170229681557452886 190773705356154066 16958873843476202 353577050252998) (.w4 190350938523632102 401454654423761818 168824824272061834 192887898441325106))))) (.seq (.seq (.seq (.w4 169523813036791850 54823056566327374 154462101553879558 509404061501821034) (.w4 172344064817141831 79871043716974662 17099615625487606 218640286100030654)) (.seq (.w4 272826632811123854 157989236186622758 135884813217107750 88739124691405290) (.w4 154464128815141166 224694270222211294 32164088839476514 83107009469295798))) (.seq (.seq (.w4 248057204352555666 7255967515874042 235951551352471554 217656412213024802) (.w4 94229256766694510 173601364933939818 395127179597515362 155213811005987370)) (.seq (.w4 352629109416334509 41730153799029970 447624199643014518 190630742778647846) (.seq (.w4 150664740624077370 190211450988990734 169519977817639946 224694265874158238) (.w4 402725895826117314 10203719269680006 248057195615028618 7255967515874042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72381308544110 217376251434706210 180496393758382614 32165153991363190) (.w4 192887932685718342 94512415721330730 186234432804821510 187543464619870322)) (.seq (.w4 337419401835127610 190501850895419694 190211704269641006 192887898395059310) (.w4 49891751014765250 172340207936670010 67775938072262798 60589346674513198))) (.seq (.seq (.w4 165582914390399846 217516422048453642 217656412214073906 164221010250106650) (.w4 190780503939287621 63404087544195946 167693770563062202 235953033023001610)) (.seq (.w4 509404495413056874 88458221006391879 234404095908193326 337671951460539090) (.w4 80014676013287854 128716358252301258 135891144117392058 178950252989975382)))) (.seq (.seq (.seq (.w4 337667536186185002 186277458646602358 190773705006060754 217375693011880366) (.w4 185141469486842090 171499253339948011 49471742123250354 107599459916907498)) (.seq (.w4 110835584952636042 92538014675044870 241581055078765866 401454667103673050) (.w4 261703895834494346 7248184663414874 235951551352471554 217656412213024802))) (.seq (.seq (.w4 116329548010029582 31748593902887126 94230614168376070 173604753720023294) (.w4 235676982589983330 154427034587040382 129975771615531470 2327629694963898)) (.seq (.w4 334462643230671038 246792211862064362 224975745090659438 235953569878055154) (.seq (.w4 18519038042117482 230603603880645642 31748593898166994 94508077655855942) (.w4 141619923146709510 326584049756475334 163904252317340958 282115143873924718)))))) (.seq (.seq (.seq (.seq (.w4 230605420725742558 150701819091161754 154468415180836793 83079325313863622) (.w4 80019469196787714 168679602879145430 88738493526515578 234967870540685522)) (.seq (.w4 172338515698063922 190643090836363354 224975732161581242 328136096447011070) (.w4 180498682983154190 235676982459439622 164144118921366142 251569242005253214))) (.seq (.seq (.w4 334462643230672722 295629039562592958 328143616959387742 234967874883621482) (.w4 217656412214073906 180501126675114974 190634157325093494 224975732161581242)) (.seq (.w4 94512376908286562 190739080404212266 295764820491578482 169519977714750750) (.seq (.w4 225114674548904122 94229256958712058 234968390164353862 395127140904147506) (.w4 171354929464547882 334432056014998822 251573412255172978 150667012595720406))))) (.seq (.seq (.seq (.w4 165869143902588198 217375907889617150 217656412213942806 93525358871522270) (.w4 94230901941408778 114037149250554494 120968705525364790 127441397153861130)) (.seq (.w4 295763347310186706 102530840205265394 298161352087505758 44830613258571338) (.w4 330813673526199534 7253167000977410 32447668641410162 223989173908739362))) (.seq (.seq (.w4 282118309333506278 224694265874158186 192887928522479650 173600257042487338) (.w4 234405478946638434 239331144930101878 150710211446643098 80969388584805609)) (.seq (.w4 509412908053018766 76400817510068575 445049449824585845 509412925571971214) (.seq (.w4 80763679653146991 445331079420119301 509401805901904014 81185892118595835) (.w4 332885915033081829 509401621113583758 74711967648221263 0))))))))
def a20 : List (Nat × Nat) := [(1674,7527172398215836295247),(53,505139988776420400585807241228),(770,177314717410557401765737783182541695876690734330961771116469272590),(826,310371418002743261057890856672921718890545),(1753,177315972971894068861552325309394263907802399694974663164263251982),(1070,4685741758432312423442590913273884),(2362,599228873367454357280277577812),(575,114252713893141042810273850),(3159,599233709661100692546886877284),(542,113043640472549476006543414),(541,113043640499571073770766390),(3162,1378199346134548531),(3163,1378199346403000371),(573,114252713893140491913609274),(577,114252713893141042810404954),(3164,194620672491620),(574,114252713884133292658868282),(576,114252713893141042810404922),(1529,6570226),(2365,185823505596500),(531,112439103775764766935121972),(530,112439103793779165444603956)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76457929167276113 509412950998497422 247256128532558215 246474003421010737) (.w4 509406890957977742 247819078486498171 250133186708183865 509412959750174862)) (.seq (.w4 446540412229300623 446749604038783381 509412977113151630 447244099671732639) (.w4 447453312955396521 509412998588643470 447807049625678259 448016280088687033))) (.seq (.seq (.w4 509409515370690702 448229262091134215 448579247221977545 509413032949430414) (.w4 448932949533569491 255202437823407373 509409532370991246 334231896417150231)) (.seq (.w4 448997976468563229 509413045834725518 334513371394126303 449423697921913313) (.seq (.w4 509413058720020622 256967015238119915 449845923271881197 509413075900283022) (.w4 450340324418433531 334581941783704065 509409553919752334 450621799395403051))))) (.seq (.seq (.seq (.w4 450831115755139593 509413101671004302 451184749349351955 451394082888430105) (.w4 509413118851397774 451747699303297571 451957050021720617 509413136031791246)) (.seq (.w4 452310649257243187 335000628080616749 509413144512805006 335217058836558395) (.w4 452660758938333757 509413157507283086 335357796325044807 453082984288301641))) (.seq (.seq (.w4 509413170392578190 335498533813531219 453645947126624853 509413187572971662) (.w4 453999499119080035 454208918554882665 509413204753365134 335639271302017651)) (.seq (.w4 454631143904850549 509413217638660238 264989052081844863 455053369254818433) (.seq (.w4 509413230523955342 455406874003944075 455616336388108945 509413247704348814) (.w4 455969823957889691 267591069125259937 509413260414138510 456392036423348903)))))) (.seq (.seq (.seq (.seq (.w4 456742266359722669 509413282065135758 457095723865780923 457305237787980481) (.w4 509413299245529230 457799411308212939 458008946704593621 509409992121366670)) (.seq (.w4 336061483767473859 278850132618195677 509413324849133710 458503098750644963) (.w4 458853393109562089 509413346491611278 336202221255963383 459275622754497273))) (.seq (.seq (.w4 509413359376906382 459628998658536195 459694085713110357 509413372262201486) (.w4 283847875539022607 336411821190099729 509409609756031118 336765171209905503)) (.seq (.w4 460116315358045541 509409622756145294 337187383675364715 460257065731302769) (.seq (.w4 509413393737562254 460754898566427427 460964524154368809 509413410918086798) (.w4 337609596140827443 461386749504336693 509409648527128718 338031808606283139))))) (.seq (.seq (.seq (.w4 290807738182082657 509413423644522638 292432862336693055 297146113478570817) (.w4 509413432240355470 338172546094773063 298548489020186897 509408467259472014)) (.seq (.w4 292995812290634039 338241468668261193 509409665592309902 462162273451287955) (.seq (.w4 292783268519424849 509413449416161422 338594758560232279 294466968713896085) (.w4 509413453712701582 462725223405237083 462790383471371673 509408463117465742)))) (.seq (.seq (.w4 463006698382205235 463216392687530857 509409678593603726 463428910847665567) (.w4 339082139796972961 509413483819022478 339298446002664311 302912622469522865)) (.seq (.w4 509413488080304270 463991860801614715 302771889276134837 509413500965075086) (.seq (.w4 339861395956609927 464342326954111881 509409712954390670 464554810755556799) (.w4 301223789789128129 509409721392412814 464977023221016007 465327515142402977))))))) (.seq (.seq (.seq (.seq (.seq (.w4 509413544066136206 305662186254414767 340352642662740913 509413552539678862) (.w4 307069561139278775 465886664049763789 509413561246529678 466243660617397183)) (.seq (.w4 466448699175150201 509409420898580622 466665873082852527 466875679053919185) (.w4 509409188970739854 327757971946775511 324585680280167377 509409360636917902))) (.seq (.seq (.w4 467228823036798071 467293519242273769 509413604197513358 331557884135912423) (.w4 467575058643493925 509413612787710094 467932510479234031 468142355103822837)) (.seq (.w4 509409261986363534 325506172130993179 328244885042177005 509413629837817998) (.seq (.w4 468495460433179647 325012346626323461 509413642719705230 468917672898638859) (.w4 468982502246524005 509413655738693774 469339885364098071 469690510425404445))))) (.seq (.seq (.seq (.w4 509409416606627982 332402309066826923 469971998287017001 509409197563558030) (.w4 331276409158935519 331627060118631477 509413694265473166 470606522760475707)) (.seq (.w4 470957190770275397 509413715870070926 329728296785589327 345274696658789893) (.w4 509409953361672334 471310210202904223 471520157903565909 509413733050464398))) (.seq (.seq (.w4 471873160156853343 472223862525211749 509409867580553358 472436110110795343) (.w4 472646092170146933 509409949185325198 472858322576254619 473068317520114817)) (.seq (.w4 509413780296546446 473421272530203787 347389757598676113 509413793064401038) (.seq (.w4 473843484995662999 345415683255248621 509413801652500622 343802045634229407) (.w4 474194251786695841 509413814657333390 474547172438095019 341338079959135409)))))) (.seq (.seq (.seq (.seq (.w4 509409764379441294 345209420519089647 341193464115308181 509409970537740430) (.w4 474828647415064239 475038702486631609 509413840427923598 475391597369013443)) (.seq (.w4 475601669619922121 509410086627031182 352105557454923547 475879034312926677) (.w4 509413866198513806 476236022299931867 476446120319857889 509413883378907278))) (.seq (.seq (.w4 476798972253877483 477149829236471029 509409893354944654 477361922207819367) (.w4 348234302787892481 509413913324271758 345631632984552711 477853538153084169)) (.seq (.w4 509410103808997518 346616795403953963 477990277026883197 509413930624989326) (.seq (.w4 360127594298651927 478416505286374681 509413943510284430 478769297092687139) (.w4 478835088504072165 509413956395579534 479191509558146351 361460006035859413))))) (.seq (.seq (.seq (.w4 509413964876200078 479472984535119159 362167382854546753 509410202485504142) (.w4 479895197000574855 479960859561895789 509413990756366478 359564644344706383)) (.seq (.w4 359911966678394905 509410168123668622 355905469644056423 480386890252891473) (.seq (.w4 509414003641661582 480739621931496795 360615422191937345 509410352807917710) (.w4 480880359419979795 480946176599205885 509414020822055054 481443309373928811)))) (.seq (.seq (.w4 354989826782999925 509414037884614798 481865521839388027 359211964318561665) (.w4 509414050773448846 358579481925301639 482212637900744537 509414059477940366)) (.seq (.w4 353372194851304847 365263693497709969 509414067958954126 364490456441730455) (.seq (.w4 482776025940830449 509410451705936014 482991421747275887 483057350593685605) (.w4 509410683634432142 483272896724248903 483338838455298161 509414093838727310)))))))) (.seq (.seq (.seq (.seq (.seq (.seq (.w4 483695109189711279 483905434835957173 509414111019120782 484258059143656895) (.w4 368358161599901485 509410511728916622 370964380912101543 484468401969247685)) (.seq (.w4 509410619211233422 363223819045349643 382289265981597757 509414128104355982) (.w4 382786329944962511 484746771684600441 509414136789710990 485102484074575319))) (.seq (.seq (.w4 485312852669183453 509411044413782158 485524696540031639 386371314568866469) (.w4 509414158172928142 485806171517007339 485873333016407265 509414171150497934)) (.seq (.w4 400378516005762551 486298045152441849 509414184035793038 486650596447925763) (.seq (.w4 486861012285732361 509411289228359822 487072808913382267 487283237635700245) (.w4 509414214101481614 487635758867330591 391018812780525093 509411276254197902))))) (.seq (.seq (.seq (.w4 384475179806796655 487986946552313385 509414235576973454 488339446309762611) (.w4 397067999339031797 509414244082235534 488620921286735419 488687485783059125)) (.seq (.w4 509411671482153102 392919429115981023 488972139035571781 509411164676274318) (.w4 393763854046898951 398897024046934761 509411121642715278 399252616097868511))) (.seq (.seq (.w4 389330010164901457 509411246187853966 390386154323225427 489675843657217621) (.w4 509411229101439118 489887558683110211 385107906989078117 509411452342352014)) (.seq (.w4 490169033660083219 490520298652120689 509411151792814222 490872721102514939) (.seq (.w4 491083265785411201 509411074483927182 491294933567974067 404385738848152253) (.w4 509414334283364494 491576408544949903 391719420730747633 509414342861502606)))))) (.seq (.seq (.seq (.seq (.w4 491857883521922711 492068458268669597 509414360134826126 492420833475868327) (.w4 387641259088885421 509414372922472590 492843045941327539 492910147304631465)) (.seq (.w4 509414385905416334 493265258406786751 399744708857247429 509411138823370894) (.w4 396156391351167727 388905117640240273 509414407283390606 402489578333058771))) (.seq (.seq (.w4 494038843235186389 509411632832428174 494250420826188987 494317006792108745) (.w4 509414428856400014 494672633291650791 494739687408610429 509414441741695118)) (.seq (.w4 418674389508994803 495164777501767413 509412229833930894 495376320734080743) (.seq (.w4 495587002851735297 509411989316155534 495798533199539719 496009228201703181) (.w4 509414480397580430 496361483153487639 496572195334993693 509412156820797582))))) (.seq (.seq (.seq (.w4 496783695618944675 428033051390850857 509412092332456078 427540851283635815) (.w4 496991951078764077 509412427404130446 497205908084404127 429299701670950709)) (.seq (.w4 509414523285125262 497768858038351679 497836612232097545 509412152527009934) (.seq (.w4 498050333015322271 416211141023709005 509412191105693838 421911351744179907) (.w4 419305218283876221 509412264123021454 429511176122445575 415786531966889621)))) (.seq (.seq (.w4 509414549042346126 498613282969270103 498680865363537513 509414562004449422) (.w4 427681588772124515 426203528466741093 509412208294869134 499176232923213523)) (.seq (.w4 423245408396324305 509414574819096718 418955864485967727 417759292050323313) (.seq (.w4 509412315661187214 499598445388672823 499666281185095509 509414592070137998) (.w4 428807488680015743 427892408391776129 509411830339319950 416985539647155571))))))) (.seq (.seq (.seq (.seq (.seq (.w4 500088364801142493 509414604955433102 418252177043535755 500512965268027277) (.w4 509414617840728206 500865082785052567 428593553212911169 509414626363685006)) (.seq (.w4 425148313979369375 501073587349171989 509414639316088974 501709507715970987) (.w4 407485528414828469 509411718651164814 422052089232665867 501918162603159457))) (.seq (.seq (.w4 509414660791711886 502272457669916607 417053439945027473 509414669302610062) (.w4 432748138357635015 503466360874414065 509412577734015118 431059288495796267)) (.seq (.w4 433238543163666593 509412646388086926 433592563288551531 438447805917771729) (.seq (.w4 509412749472151694 431762975938228427 503184868717834209 509412564848851086) (.w4 436829525523738655 437460646339489933 509412448823523470 430074126076391347))))) (.seq (.seq (.seq (.w4 503325631975993337 509414690857793678 433029613334607835 430564505115111561) (.w4 509414673610160270 502976145112348619 429719938451058693 509412483176052878)) (.seq (.w4 435985100592820179 434788626925565901 509412599144888462 509450069510893631) (.w4 169522632035733433 117167268557949394 6653156889138466 70590169287914))) (.seq (.seq (.w4 108447260808783138 2337203268160806 225114674548904122 234967870595471610) (.w4 395127140904147506 180498682983154190 94508099129514538 146870969156082074)) (.seq (.w4 316171296774099234 162343400877140834 89301516325817182 230888459247624406) (.seq (.w4 230640940168714650 168677799234835597 43005556136580190 170227809780179494) (.w4 316172014040323366 158123527179806734 102529985507036978 182616174986988382)))))) (.seq (.seq (.seq (.seq (.w4 224410914001849646 241582755886733566 288306549546490586 16830347070605198) (.w4 229754759418938950 224270374175316362 168821452985408146 234967870605960482)) (.seq (.w4 71603912905938 217656412437545166 211551127016414 328134515953696978) (.w4 180496393633474130 395123352725031542 94512415493657694 220615398939662854))) (.seq (.seq (.w4 190349130657110150 52706191552228238 251578794285793486 328134052033790854) (.w4 395127140904145514 180498682983154190 94508099129514538 220894220621353147)) (.seq (.w4 161782684368017543 163471238026301726 501109814008026402 168821976933406854) (.seq (.w4 231865525625495230 248049825584847290 170925900956636462 7537133202517106) (.w4 190217931836556166 224272023403167814 180500890697409646 234401141023246966))))) (.seq (.seq (.seq (.w4 192887928522479650 94512415721330730 293231451210547271 190351067357322698) (.w4 42716497076985291 120968705399526698 88457383712600334 178951644448361662)) (.seq (.w4 187538387872593586 212461336468362 7399376259192110 251578794285804658) (.seq (.w4 224975745090659438 192887928522479858 2475196463126570 180498682983154190) (.w4 94508099129514538 293231451210548475 283521130442498594 44402748550616274)))) (.seq (.seq (.w4 150108782732185358 192887584865454926 180496393971898410 32445800165476982) (.w4 234405478865638214 110842635993057918 114915704820271622 231731359411934382)) (.seq (.w4 190353025860443018 223988834496218002 2475196304398590 94508077655855942) (.seq (.w4 85076323915635206 32166193384980686 395125560482136590 235670222180914186) (.w4 32200853817330274 57493972257543461 127865469281050906 119113522)))))))))
def a21 : List (Nat × Nat) := [(532,112439103793780815853027412),(543,113043640499571624667562070),(3169,1378199346402983987),(1756,18963730314624701161477),(1740,477437641634791429),(1751,10506867567506247105960574701617157),(1758,477437641366290437),(1760,4685972941565099106309),(1742,1378133375302656005),(1777,10425475487314469193656796682108933),(3171,2576046777649619112511537881923596),(3172,10506793286871985423607739615117323),(3173,33249371199532282899939335),(3174,32040223784792790480814087),(3175,745278593445486208521060614192),(3177,675991428499382830740651081735),(3178,750230353602627727420291416109),(3179,86140687577021336420581383),(3180,4686036012302324105223),(3181,2596462899286763509423144079704069),(3182,5731479368838595905575630855046988517469159435),(3183,58825032815886564390375854228065304583),(2369,836932096972505629842068389893),(3184,19111398886243503472724),(3186,282581602615301),(3187,1272640747469785262181719556110),(3188,10425589372660001109784531604725802),(3189,10425589377797714311073338593984526),(2371,1282562098443769935979916705834),(1813,514559114756133699354355892600709904220202),(2373,22683533385),(2374,1522286499549929556),(2375,53340384815040907685214665621996470332),(3190,10425589377797714311073338593755143),(3191,1594344094527422511),(2376,1272628355389824882277924126734),(3192,2332910791634280459),(3193,38387933131228752191848507),(3194,11843386218201142009901),(1825,13946306040904549089338),(3195,2314893643137540139),(3196,168228903354419),(3198,1272658578129486893780723646490),(3199,282581602615373),(3200,90975652837095918010466315),(2377,114860423438913077812838460),(2378,58989644361946007448405701821456875582),(3201,155349661324370776749850635),(3202,5537414772230064378636236896206896),(3203,85405697954276143281806147845439455243),(3204,107001003591301743832834053),(3205,282579790553099),(3206,85407320596562641782027187933658955787),(3207,6389389866671031896707835588067366),(3208,12507342876025895116807),(3209,18963703301824238182407),(3210,85405495192077108249877193184864755754),(3211,10425430913916899409806719163940875),(3212,10425430913916899409806719164194830),(3213,155351026554570116608417799),(2379,7200765478979982011981579510431758),(2380,58987291498432022720306115893648261131),(3214,345748155015744436951377302422464311451690),(2381,1522286499415621663),(3215,1272641050697567036393218801726),(3216,10507229085288471733814245229821959),(3217,10506629871532691244220591204565003),(2382,943378014504296682061726089248),(3218,11179235871504128647173),(3219,10425438340951860600577807025020935),(3220,14130714923297656905733),(2383,6146080179590095149936322443558926),(3221,1272664624123788154565638078475),(3223,10668864401953937022917588881801296),(3224,314458835162307020568578326539),(3225,32040297805985956850368518),(3226,2297149637169963411318684826991022918909132808),(3227,345748155015774146606326812664583514734597),(3228,7114276937),(2384,10425549763715866883085385949462542),(3229,6145887060944520150041335412998206),(3230,2832475054153956100365506519640308243205570565),(3231,85408050778171209868930519435294785595),(1882,10425475487314469193655146944905221),(3232,18963815925353651290171),(3233,107002405606914390026403926),(3234,155349882752853102899068939),(3235,6876038943838799934749145643040779),(3236,18964342891594057400393),(3237,913661408194322084036212269068),(3238,4137839364293600601121660225044491),(3239,282583817338970),(3240,921115645130143311849325010981),(1901,113048289047551349728223289),(3241,8929251072800879558729),(3242,4722938508749382041673),(3243,2314920035846414343),(3245,5731528378804819485372655257721369498354966542),(3246,18964342892693569028169),(3247,18963982571184516186122),(3248,6876197406207055599940127332663338),(3249,49848869411338061616454578435009126442),(3250,168229171806259),(3252,1697927435846754352),(3253,316946806122531521635402522631),(3254,18963581704635104583691),(2480,37782695404119447881228293),(2387,7708152535544430141350882214117403),(3255,505123061527319812967426564103),(1981,33897504620557697799287502759169982475),(3256,4137968120031803907822011587592199),(3257,3911002502343161946119),(3258,742806038429410185324110667821),(3260,10425619080802870787615101706190874),(3261,282581602615375),(2388,37480242601799905790558284),(3262,7464803268231900817575073582284845),(3263,10425787448507227767199033092194363),(3264,38388006967748490349215773),(3265,155351653622273082061594635),(2389,913667453561447555463341776928),(3266,61149031382808385748981256515991642129),(3267,943371969137171210633791250444),(2016,1272641050697553520645326225413),(3268,2297150998798094477010249498083604369871323147),(2390,3763541162287446990854),(2391,567506335982895177),(2392,115154907193736388782850065),(2393,21270224038766493743232974013568483335),(3269,37220980292881031371050335414547382278),(2394,14056995498251336155168),(2395,2497857707910755357065224696911809678925840398),(2396,7200760526615288182684069608898572),(3270,705687481594378197853159399436),(3272,10506793286872354394521309561856012),(3273,7484526094180440262886136620744763),(3274,10506714058709839986047634871779339),(3275,309512213345790288809011920907),(3276,8255004745),(2398,7200760521476541765559405162766348),(3277,1282567539901338384358252453899),(3278,675953044551095151863494352913),(2400,1272650116276037953679385640974),(2401,91580816858302515929317438),(2072,58280156700679),(2066,1332096630105305011522622013519),(3279,284780625870927),(2077,58280156717061),(3280,2332922887805812820),(2111,13946306041455445885018),(3281,82513910064146349539590192),(2402,82513909992081057577697311),(2116,506393333694625967731268997527534532223024),(2121,1675407239156768773),(2125,1675407238954909701),(2081,13724918087123332661300),(3282,2698700540937897798804313060094497164443566084),(2403,2596428230920296442840315194384396),(2404,1594363885401006090),(3283,7748756968530500814970494204207151),(3284,1594336397811826733),(2080,329431551109266541013735470732807863132165),(3285,284781766582331),(2405,6145884582343805010759267882876987),(2085,16750702085251054239823),(2092,71032472504115234071461967),(3286,948304084434256460844915597354),(3287,1302351308412765010762826072078),(2406,6145887060943966675652733324214331),(3288,155351690758967155573112837),(2124,1272679131897854944903837499397),(3289,282581669634123),(3290,2350933986706579531),(3291,2596462903820825678333456723550270),(2407,10709652049460916283127956039245850),(3292,508956240815448109),(2408,10750182202115584089750174137819148),(2409,86072259083300010849304553801730449450),(3293,10425787448507227803238276881170494),(2410,7200795188029177299785081566765067),(2412,10750018787380974343239257982877707),(2152,13798732086666477748310),(3294,18963581695287175004171),(3296,155351690758988598130458701),(2413,91580853774308661485273150),(2151,1277630287592077665235232235597),(3297,4137921068336119446558433538539527),(2414,107296852472743255251435534),(3298,5781080982415796209596850191597613),(3299,1594344094661730404),(2415,403606840814001699414088212497),(3300,5537692067171976164509483176165421),(2416,403606838895310617873446420497),(2140,121984235297297945261291873843926878072774337061019656),(2417,1522270006607003677),(3303,356558771611905412240435691525),(3304,264948488252744746711063339015),(3306,3911160149773751222279),(3307,32040297805984857204523012),(2171,155356339342999868854984709),(3308,156559804809238255111610410),(2418,2386955633409859589),(3309,10588017038654661145144210299338838),(2181,58989644555064955882234467447885774853),(2419,4169369526959174164487),(3310,38085295888491169543127118),(3311,89063022103527237006062602640324902954),(3312,10425468058163076184342160411582509),(2206,8133845476310577740088518070321231),(3314,155351653743860925346455559),(2347,7600923338567835975710),(3315,10425698316522093959923790201987083),(3316,262474119626600928621688307716),(3317,280419590171341450411687159354607305629710),(2293,5128703808732473450513),(2328,5128703817528566472721),(2292,62264808477025174137724945),(2306,181105814218125150342060957891926934430265214666776602),(2333,27204004141624194083438597),(3319,3286064826717614564952886288171012),(2298,236857797601044122900810388770361847398414),(3320,115759370103550851270099024),(3321,7484714261066411658691323673804811),(2355,314474553079795636238438211589),(2313,42014858186530580595073069),(3322,228690854215432291382917353455169617338375),(3323,430836383042511873995176271879),(3324,2231327523568584797105166097719307),(3325,1272640143818734888531324690477),(3326,253190852651331269006359562982537627287564),(2310,76423172407375),(2312,76423172407373),(2299,252569994480509230829185630280),(2332,699659429127890646463791031007322057433135),(3327,247612188661080811325081354247),(3328,345748155015744436045457795546978110128134),(3329,5152048990365477618805675859099653),(2309,76775644906011325688053833),(3330,72540235158837509616951313),(3331,61659386111301511708549127),(2329,61660345504147671477362705),(3332,18635684797546840886945130328243698855954297765899),(3333,314474553079791115596246261765),(3334,38388006967750141898465322),(3335,8929156489509103353929),(3337,194622887116877),(2346,62481302032188001354976750800286171221),(2361,329427562958749092179294010824680052678735),(3338,155349661256799736888918027),(3339,2028448958170819151463019716902920),(2295,21103725765569331516797699135289769991),(2353,2474676826846767943890582364209157),(3341,3911169153671517904901),(2356,628912230269151267499742191621),(3342,314474552858308589521926987781),(3343,156559804809231657840492556),(3345,7484838055977735623287274545594452),(3346,10425589377797935843146705597227050),(3347,430836383042511867947795185671),(2342,67707483715245944877948992),(2433,42014083297162751234940942),(2453,42013493001352392529289230),(2471,356560281920481075552468451333),(3348,62264808413956084502618129),(3349,272377033965201513681655144455),(3350,2920857644432011792755342788640775),(3351,26919787898574278389361152211382575118),(3352,38387305829319361037590535),(3353,2596457937551270940335562444341255),(3355,42206518322393151718294866862916624415),(2451,344186020716932911514788421649),(3356,579394326392345546768020512779),(3357,38388006967729796906590219),(3358,37783101182928032173891589),(2470,539779639417951980397695049733),(3359,61659828995313607408492551),(3360,42205565041709907580627789720156758045),(3361,3529372030965894859051421892059143),(3362,32040223991958374279495687),(3363,32040223991974866953912327),(3364,10425500234931547092433839681798155),(2468,16617175572172675908627586489918799876),(3365,10506629872137154154030654570987531),(3366,356550005903444902214434406411),(2491,42014858213568672979869741),(2454,579393721486867013967339167751),(3367,18777576770468336691596924560110370821),(2442,58989644555064653576938544300225445893),(3368,2576145824338885399352163405373447),(3369,2576145826152495489702991681929223),(3370,1302383647990159502726368976907),(3371,10425473007202781053625351291527182),(3372,314473646311490816139833237515),(2425,62569475194907480207917086),(2427,4543769834503098698878528986390575),(2452,43526458106345442427273233),(2469,34155475173856752131227653),(2424,4746385938780289681727716954841095),(2475,236854806412103189659342679172003693445125),(3373,32040297571769085319036933),(3374,5821331361528205935858389898092558),(3375,32040297760949960576663558),(3376,2350937286449512534),(3377,1272644071240922356427876565003),(3378,699649459126791903575181777927973846114318),(3379,1272654952569684296642643484686),(2502,155351653671811026816049159),(2501,155350288612749572309229582),(2421,5111511406141380682684729299271739),(3381,38387564214349029508898823),(3382,356558770689424084570789232647),(3383,86746847429645348754546695),(3384,34231150303103609192035126590742847519),(3385,34230541830815499641791786739499646981),(3386,23928923441537512182981423403936874502),(3387,61314130224211047484535166760053481484),(3389,356560887379659186281784655877),(3390,386275075099967148521490194437),(2457,34230440418775641669755166036735434766),(3391,62263849030124821777883141),(3392,710650122821860605650371657776),(2474,510074821684402770778253303813),(3393,314474553079809153086849130544),(2455,42014858182026981907095581),(3394,262473514942388729870215798791),(3395,262473514942388731520288546823),(2506,535977838915461126),(2462,6146080174451201167867366953181198),(2463,7200765473841088029912624020054030),(3396,4137928510183004791567610173169681),(3397,5537692071706001430923349903147056),(2558,4137878982001672094639587739181067),(3398,158977914657858996427431947),(3399,4421879762708202874942624205365259),(3400,19406537766078706720785),(3401,28580694089083760526751861755395317771),(2553,25921893251983011862641426197127602181),(3402,4178681496275836702792228112932878),(3403,4686035988111524339729),(3404,41712626605526134473072654),(2549,3164293609861207502749552118808581),(2568,3164370362142683767475829607710727),(3405,158978836936514786029707278),(3406,1940352686915632230420989699192164982527737867),(3408,505128501693440507211042398218),(2573,43525498826088723586883589),(2529,4178485896610993898568769358897166),(3409,10425668605960597708468384266567691),(2523,381312736104056768759819624458),(3410,85408050778171210422368871543112122430),(3411,425884018422469553330674049029),(2554,425884017832070160180605984773),(2566,425885528989344678467074367493),(2557,86072624211243856481799574632056553532),(2521,779940612646099376882682675231),(2528,87733469596619929203022239155406233611),(3412,539780243364262881655867547655),(3413,158982378918567261476855855),(3414,18963824933653155889229),(3415,38388006967739144768806941),(2512,43525498875653609329139719),(2562,6014043934330934648875),(2564,1013422072787435584),(3416,236859458791156178277577148666905136054283),(2559,1307303068200926604493131563022),(3417,2274896534494071842126566541726688615646502918),(3418,47153235722831261908557853),(3420,280416599246029746011431126270853758820369),(3421,2810128032381172149075378073710618510098800681),(2522,85405697892361609716373870884939726859),(3422,60154747361661461890008688180681203754),(3423,505117317912123955878715031559),(3424,32040002554468296099602439),(2552,37782289526180541676888069),(3425,43525498826089273476915205),(2547,25921893251983011862645929796822081541),(2518,38386715565017706981965831),(3426,61659386111300961952735239),(3427,481873729450087206376446330655767802388491),(2510,14130777963797640634375),(3428,5111484171158285003459321211232263),(2595,42205585329074899199974796875954118661),(3429,61151668373355732014097363044137304109),(2589,47153235722816417159290909),(2620,4237647977733958188369042043538506505724993577),(3430,579393721486740903282235252741),(2587,82514943135846674934767621),(3431,37782842901497649820033066),(2585,56165643412515207066530512501987319820),(3432,22930785425837136102603507358121443332),(2641,1272631679935828822508154601486),(3433,42014858213552178292170783),(2588,4746509732784107413180079304581125),(3434,86140134071103138356895749),(3435,1282540036617464109825899438092),(3436,58280156717133),(3437,10588348846174669236180060228763734),(3438,1825597622314950082729754690166795),(3439,42205585329074899347566755066167926791),(3440,512569139689850404146942017552),(3019,1332096630954053429734069583951),(2617,7200760526615472650124806704414732),(2601,10425502715647292169781742190059562),(2635,512569140058812307218897403920),(3441,699649458944250217142316744112448584540174),(3442,699649458680564033991542541655352692416526),(2626,2698669232135815606975837702880323088199794767),(2580,56165643412515207066598066496397877260),(2575,1355632968009457669),(2716,10872430665),(3443,316950433158213266705129791499),(2719,6014147514922535591953),(2718,6014147514922535460881),(3444,37783101309043115525775371),(3445,460551476239528309801422790685),(3446,38690238422633454200266763),(3447,309517049049055229378124029963),(3448,567514583058161710),(2725,76170591709424493565804617),(3449,2368963780324958256),(2729,554659707074910159346854338588),(2745,3579087227398343761927),(3450,2693436328685173088270),(3451,32040113234932738356912138),(2872,4685932414116187856902),(3452,539780244434331696906549960763),(3453,401130958816739848526481203214),(2844,21103238910973866391548751364449484808),(3454,189218266232102835704770949334114203320326),(3455,1272641050697580548841569738814),(3456,10425559657262764591815116653322269),(3457,212357466472770505804448074261899994439692),(3458,1272636515233278920200409956363),(3459,155351690758978152098938942),(2782,1825629813592301983884723773071366),(3460,18963581706284506243101),(3461,236864443761312890769503031812850106834951),(3462,19406537777623578714129),(3463,579394628697767598744538554397),(3464,17780331217931141716942888749810941963),(3465,296752478784150624407891910414506706329614),(2778,391216256344453741178922418183),(2779,86745150360731160580587552),(2731,76775054619208167579435081),(3466,23097932884709229865280636586159243293),(3467,21269798120546635782262473238027436036),(3468,4077165467035421436110451251470348),(3469,15712949174028744911515452390230941747816062599173),(2877,36224059273757005723124461023304728587),(2821,1312245761266738975243984150540),(3470,37783101155916330148667403),(3471,4612231016109606035501),(2733,7121172875864326086672),(3472,23112682199990647825641433853567510084118712131596),(2871,5731637264177385827429379423313292686237220870),(2791,2810068140358384191858793110656129053210419212),(3473,47190170025902436295105074111470346245),(3474,6146080174451791481692674259673102),(2753,85737741331417544533556558508969066525),(2797,89065131488985830723012294414296383520),(2746,1684412239320629255),(2834,30226466291654749630038020),(2743,97019470242390025508724741),(2836,702364075508290931038698991483608455421968),(3476,345747988436289599732755561508352272302112),(2766,675953043075175455590000459787),(2772,7140245057271864425207129975291933),(2773,7140245062107678384126237419495453),(3477,286979649126407),(3479,85407807584861071685224847501207191636),(2768,4746581548117166101546932002496526),(3480,273613942832937522216868751930186998595596),(3481,1302347076176128046797988937739),(2736,1307292489472707573448326610955),(2820,11843079928893306773509),(3482,18963982531048381849617),(3484,409718746984430149465741738827891146596364),(3485,1302351611603536190040911249486),(2750,113043640468038178925305910),(3487,794786824771748612983987871764),(3488,1602498547337295012835567480168452),(3489,7160230360359319407637989951651851),(2732,7600927842165315936272),(3490,4649083970763082203214),(2735,869283796980670480),(2873,4649011904371877380174),(3491,4612122911027120054289),(3492,47358169224648878249381947001828114443),(2748,71032472477072744512536653),(2783,502293662248648622964573463242007610900497),(3493,32040113234932738356912135),(3494,163828412900671648206831722),(3495,208364567740493),(3496,311992930123763686755507994631),(3497,21269940107316474853238344749961969670),(3498,262462935586944383617297915911),(3499,316946806122608092174916657159),(2754,159582930992512568222416925),(3500,4169310973565740392455),(3501,111530933639988955593678860),(2858,174245343018571216337292490117288063762437),(3502,42014083297172098895839261),(3503,2430996301713049524387777789102861337355345927),(3504,2430993580617188653190360682633757442342887429),(3505,10425698310476431754106125999890461),(2840,1272627750742461159868597526542),(2747,19111452930538543431757),(2814,155356339342999871203819525),(2852,42014083288163248561709063),(2763,19849601935906819891279),(3508,5128672277485687406609),(2859,194622887116879),(3509,5128757855776158228497),(3510,5128672277486492712989),(2862,5128672287383372423197),(3511,53338092902755089882426551282113445917),(2738,185826794070106),(3512,19998585559164019556498),(3513,32039449021541694679613445),(3514,32040297715884273394892805),(2847,159581787267356197885550597),(3515,21270203795975807863706503109467701279),(3516,20937876514619370448845423653553807392),(2974,24427140598084542861335825837220814893),(3517,2596462900192387773798066940018705),(3518,62263849151748952973484079),(3001,23202765913202510973915163608958086863494486016012),(3519,38085295888491169543127086),(3520,158978468154773844265803855),(3521,3164365415218709645860502480453643),(2945,745277685275156750984351416331),(3522,28580937490383240295377784043099750411),(3523,3529453741960216980798605459955723),(3524,3894532150976236562849387765678091),(3525,1272674900546742765667458867211),(3526,594249001958305085866054639627),(3527,38690238422652147642785803),(3528,61659201774500901290614796),(2984,1272635609424457021002631749646),(3529,4178681490532848763812380827574284),(3530,34231758775400181887044504607508250636),(3041,10709421785057822829809241153871904),(2969,1639270847501235937334397124840933575434174495),(3037,304917427475771399074164120326464585596932),(2955,18635785154983622718407441898295077082881826324486),(3531,314458835273050535405618823179),(3047,479173737051079970902603820119895654801440),(3532,21270224078385410555979585542787776524),(3533,32644908298738764502876165),(3050,745954114741485395352874374258826265624618),(3535,20771418761662879209662605869908860939),(3536,234132215169731783357678465646196829569036),(3010,114248139087090064462159901),(3537,314468809206210253030265405454),(2983,280417097138588515452445580538055785299979),(3538,505111877709042220043830820881),(3539,33550606426680865029619743),(2957,1307303370690671966077294215199),(2992,280417096935724800195666950968359388282891),(2997,33898295723672386187878084892443648032),(3039,31904068356782786734928720449264549920),(2979,85406428232438291998545088539135434756),(3009,275403178962443017888175478313728042740365164961955912),(3051,1538898434971885725644280143983363716922064907),(2981,13724936101521842143284),(2954,87732739432349473063291927173014110230),(3541,5537602935488852415169220728422411),(3542,262471096943112500926746959897),(2970,187092123943279952257931943169398014154284444802064395),(3543,2596410903386929743737726697734175),(3544,4178493325158514307408243007807502),(3038,19480338271315845365820),(3545,7464803268231900817575073582276653),(3028,1312284146211204886646122348573),(2996,10709666906554887144605286597787727),(3546,42205565031804271609212885079402389536),(2932,1272641050697621085085432815647),(3007,344404805534341457321562366683101916422173),(3547,4686036006802953723935),(2976,200107135394120503987539592629539588792349),(3548,326692176030713720952170908179379385663535),(2968,2981746971667853236494848128851979),(3021,10506674456415166958847490613575709),(3549,10425668597799868711644529087078411),(3029,363978250639010027169953062916),(3550,10506567979970450522691798506487820),(3551,1272664624123846709057442930702),(3046,7200760526614476498921579155398668),(3552,794796194426470486323407093789),(3040,425895806260971140541175046192),(2908,878975814386725004809043394574),(2962,155350546867150111568535559),(2999,24426471159712985693063086108051619851),(3553,32342344766423430926163997),(3554,38388006967750139616673823),(2971,436964765097182320940797210676225544536070),(3555,10506567979970450468646953509167115),(3556,2576128486830663122245878164865029),(3557,97020208193217768257331212),(3558,97020208193217768257331211),(2960,5781110697208532847708511704416288),(3045,409741843436500863645965470249606042451979),(3559,63307647664669117553287461336166686749),(3020,7586512544563427612548294582476857),(3013,13798700538925473538073),(3560,505107344274112142335855960071),(3562,2150168174593035315814128137912325),(3564,158978357424742315162181637),(3565,1594342995150086246),(2895,18963788876265613107223),(2882,4722929500450615812169),(2998,111531671563806645584257056),(3048,1918064197034083484055532614415397825923891211),(3566,196023414602948086026660026865357120716811),(3567,2314918933247402031),(3568,45363394240127923369519633738875633675),(3044,10425522522687957570796495441068043),(2963,6511277443242224437868221723844667),(3569,675949417515381900289952456721),(3074,44431602894989885712744453),(3068,10425522520873941602539199640363012),(3577,28714903148223997665468447),(3082,3114379664933643932273352943692399770170291737109363507279),(3062,5172598827661785333344664785412241),(3112,2596388618048112740269185506213917),(3078,1739626921491942969752059987728345601423867916),(3098,31904068287451495110898151267680780320),(3080,5152096032389386453154510825570309),(3572,11843386224800426483772),(3115,162000782631741826571829280),(3122,222854597428382110716061122568),(3067,97021019953560146892423200),(3064,3164419881861056170317719890272283),(3575,10425698315916487288926363879464971),(3079,363986410999053961749636169740),(3103,2497961153916675950622211069285178259551109132),(3107,112434418212679907870711833),(3108,112434418212679907870711849),(3052,62267096021927796677386265),(3055,154160655433956304803395039392670536267345189354455052),(3070,27204004141615397990416389),(3576,401130960735345374321741242399),(3574,85407320603987863870938817198704246795),(3076,16617317566371062020450986508178137102),(3106,18963748357064045993998),(3059,1272664624123801664814630649870),(3570,62263738471284510716174350),(3573,86070109185024456228153242129307107332),(3073,58824423962259429027204137315224133643),(3053,7600963869864232992845),(3060,927829494034579533),(3097,2810155253142837297753594031171316839973584944),(3571,13023973341918210564175),(3089,19775486161100558934048),(3087,10072498778329334784032),(3619,5537484086291174736960775082065932),(770,21644862963659172423765994032237728895153470578682536768684046),(1070,69822993255143050675576897),(1569,86444025692458073482059783),(17,69520761800239393381900333),(1323,2687563783289578882833829103908226606126170224),(228,69520761800239393381900353),(908,300143295410277853468141825317263732880603088743865700373772398796464121722131481629869461357229743800348)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 172338777923325489 60592704974815254 338127001995783014 345173217925071074) (.w4 328136302634671086 386396447544383522 190207284798100842 395127651987297290)) (.seq (.w4 88744407596178415 129410064293103202 178952902673240826 416936787395163174) (.w4 779315426035510 7248223630852098 235953033013696742 190218773835617642))) (.seq (.seq (.w4 125058582473447942 168260457255609990 464364328567379014 121249871208060194) (.w4 66790690757612290 221738989078645950 445654643759193514 390900223049536722)) (.seq (.w4 334472801259033278 47641364298139502 224412769228620478 217374168481075810) (.seq (.w4 118156322205800486 6691707467275246 110833527455818862 142078817523142398) (.w4 88739154896820582 259173545977782554 54817821157425378 180495904352703734))))) (.seq (.seq (.seq (.w4 225116478338828918 93525359056983402 395121480349586718 94512059089361450) (.w4 57506796919750847 190208650454307618 315748972822431507 161505783679356638)) (.seq (.w4 364028102981136506 190348438865649658 60874785664481362 158966117821384466) (.w4 115196333688950902 232012834429406398 282115143964623906 90288160633195806))) (.seq (.seq (.w4 154463776609864782 228356124867236226 136593040560298342 178951665943906778) (.w4 18659509047205062 2475196270970390 224975732139037706 173606334232860926)) (.seq (.w4 32171360366037602 223990866205027294 6685032903936638 11902013829316799) (.seq (.w4 115479003024140502 401457823790994110 6690247029497954 7959577441013342) (.w4 118150794381437670 32171360364729630 224975744938486966 173602567535007986)))))) (.seq (.seq (.seq (.seq (.w4 192887365881236066 94512415721330730 86487874728400935 60870915835368226) (.w4 131670127523856386 154468419475673790 298155077166895046 118157030823235166)) (.seq (.w4 18659509414854882 188805145545475606 241583275508575930 192887898458626086) (.w4 180501126860576802 224975732270771166 225112496782641762 7215673050862186))) (.seq (.seq (.w4 217381774846787586 88458448790657059 276905717995346634 223991282808465266) (.w4 163471237994584294 226941925258465511 229903992638868318 224272023442758030)) (.seq (.w4 138312577830035282 138141629606467889 165584503584266462 230183178397978455) (.seq (.w4 298297326682575558 223987928310549386 92117769485097190 400999328557370126) (.w4 190389790817977242 232751723313046429 87646944508589609 487831914956273193))))) (.seq (.seq (.seq (.w4 648833410236922 349240603503429578 60629843574458042 639978251171953) (.w4 349240079517418918 219768741489096134 224412769656050334 22850174308391446)) (.seq (.w4 247502268858171398 349561802941970435 103064061508919517 231309116810803214) (.w4 165585023291038062 86491971101100834 138422426160761243 148411914310195638))) (.seq (.seq (.w4 313323940682864934 154747936155310542 88737711703003594 164036455553765126) (.w4 222577906705469454 49048554894589970 219768299109811386 229620576293393067)) (.seq (.w4 88457864531353234 226380371166300634 403290044101332731 416935253829294650) (.seq (.w4 64105928093533630 64007079625819930 400890754981240937 237642509936831890) (.w4 388511451422241982 51864309593975587 453955977866844338 215721967514760382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46102705168001993 59323473579673282 289814964646512858 332924727519152342) (.w4 172202550022184426 269478916237103850 165865742567276665 83702783869062)) (.seq (.w4 331093460683405106 55098793292935410 170367980406243878 167553209064950154) (.w4 400856142880507798 221872708753890790 43706199670200490 25552541134002339))) (.seq (.seq (.w4 397097482948778150 264622443246459966 171348663445424078 78896909647321254) (.w4 488020832501434174 222437672730964910 213062852057267 172064295131879586)) (.seq (.w4 71947185358486 85958043523821590 166571053404595529 215575088225130478) (.seq (.w4 64256076012914209 235812316993886186 18367988193729071 247501077962134250) (.w4 244778238393653354 142501231940147578 239190652377831714 183740939807333002))))) (.seq (.seq (.seq (.w4 226523887653694746 191619637585682811 266216874706442522 94088128503155386) (.w4 90849130501278323 114215741186707266 114914863008911206 92962224440021706)) (.seq (.w4 138419724526586327 165581849235758146 90994399317135218 114774941561850354) (.w4 153907419407657230 116745068856810974 109145502211182886 169243738284689882))) (.seq (.seq (.w4 171355187297327750 150807213342527378 238939907823047326 38633795646991601) (.w4 372467460223992907 172338915151909446 249603667411013638 506166601220827418)) (.seq (.w4 162205614213635962 138560766871145738 89026075751812286 366980270287030738) (.seq (.w4 94508112020180946 226523887595360874 239049923426194122 231449854214738694) (.w4 152352933358147954 286903365561584210 192182772155749714 396120025520841823)))))) (.seq (.seq (.seq (.seq (.w4 20901039586739002 19950146754390858 233556905033010701 257623727402490354) (.w4 233420127594684182 49864801317755378 42727767078141954 185424267309416974)) (.seq (.w4 251010616957282450 165866485382580838 91416955366872406 88456236701913542) (.w4 263394081488572226 233701727129505294 162066117874487966 128711732642515418))) (.seq (.seq (.w4 229479460797094842 231027581704805302 17349760101978830 28640579271591726) (.w4 167688835515744782 140399063189652738 313638601667056462 126598449667578950)) (.seq (.w4 166148467209345974 167135566491094446 109145695474097942 262689230082083546) (.seq (.w4 233701727129639346 167697412759425742 289293528853713582 229198002944022950) (.w4 180819388197837226 166003512180416121 14575102958539375 50032179258012342))))) (.seq (.seq (.seq (.w4 475805417234302346 16818273997357521 119452448674086914 140109476460434741) (.w4 226101928597987686 152775772890141386 14010108360829999 14040121441854918)) (.seq (.w4 65103194041299313 16396434937153098 168818678212664218 169245624032367958) (.seq (.w4 231027581702707626 284928875723958478 184304608132407258 365114958516396062) (.w4 276028059496286426 135605477124414630 407087430772656626 16958873992500566)))) (.seq (.seq (.w4 169243691112792530 290558152006900198 236093865023571186 192887898457578034) (.w4 229196078795397370 289292798854764970 226100605803238618 219763470546606598)) (.seq (.w4 73965627240285622 70383777154782 19212189773268378 173886391720942670) (.seq (.w4 166707998395276850 179378353665675962 139549094790107578 88739893498678066) (.w4 139263977501298446 3078754340722 0 0))))))))
def a22 : List (Nat × Nat) := [(452,3089864234873095218866678119637457939587764270564140187680),(669,918844286891581579),(1544,29319292068374341209956359),(1081,1563325810670266508251039068143407773865623054485082325104),(982,11752113857777162323852940351593489178977005991153330601672732),(981,90059943338079429215285363931385790603),(707,21376970576559745587888902623540468887075446415390),(1352,4868288396624006090896598647709713),(1653,154147450948357527495491755),(622,2819564451957516764444675461742621),(138,23097932884709229865280636586159218705),(1655,23097932884709229865280636586159235101),(430,10322937023665213389376252735335370699905117011975),(3612,1550025667040952105492336442941195777657266180),(3584,27915978674189710822916340947488153605),(2483,10035537725190106652679),(2103,18816827502295768326319),(1715,39050433601859535858926522632047255582),(614,111225861386503995550990384),(1654,405595937213445878022081255521202818731068243347210316),(1027,336004801096085145403211324303377848229122603240882288),(1194,17539759280336013780663217380217632389171477979161),(958,611189671458484276701770491305080527274130),(454,7159930777962601454048178795175965),(1688,11693362438026413582240397917146110604104590999556),(2760,411095330918297882559827251707204482678798),(1532,174245675893517253408520438988892820537355),(300,25922522093339852434273191115396210717),(1914,34897299283258311199514588409611962607182761140236),(137,1806572718381969154155358474646470734207229969),(1576,29781262778792306197466284582668141902057451864068),(181,218045625931975587917815743836794733864242337097757869473204879364),(179,500945160446927306527626297457314592038922),(1580,14251068381828305673324750132358285908199300374532),(610,14251057231455540153054615905653234673712359325700),(1531,10466421581475033482593725919240197),(1675,3925388531663511721942701959807061407438536709),(1210,871548477747684348347361255449),(130,32040297805988705629470792),(1012,19849750585484942876810),(2142,579418507860662790940942467116),(1291,594281949061142761728270794824),(668,49693743230308240659224173859329724223202995863568),(629,6043823209920299094070072895201969109082456206),(1697,330794507839491603648267331966845894934670),(274,143688082964719573487365593479281577026991197767589902),(660,330794507839491603648267331966845894934600),(2327,5111781311829329572437758734729288),(141,190082904891642590057724269539343949897785874785312785),(708,1094412443908635797194284441658),(1989,1084558189350657410041363284102),(27,3204781663788499104547317009793041),(1284,4929133146534191638167361688240175),(1179,49330140692104513873397642753649836273474068381728),(3380,1967854491163736155127445419038098890349225478990522982426),(848,9642596909004476818432414478622243452861840245525281643823114),(2827,345732738692988807910060586433325532366369621971173408),(99,47319282426758987601549987393957722042677827158020),(1550,10506605125729629138051112488099844),(1604,40379458726496113850332943807787819012),(716,78020428982576501797360173829723544378414496960369148359485069569927394023538804487944347641476184948596210062378988334679048251)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150945356549008689 229196164693693782 137435326589639142 92401366132658062) (.w4 184298625342444646 44548670222311454 226100605803238618 220618186101987846)) (.seq (.w4 223564023904805598 309523732170086598 479989462637810406 67349689341383726) (.w4 263113813592054866 72351286368454 775608895997074 297458515235504134))) (.seq (.seq (.w4 41737480791988282 172193676453810970 165584503584266462 137437151948509898) (.w4 236094337406675150 111537279434823018 184298625342444646 284929945215246366)) (.seq (.w4 268602802151725574 255093589074444814 88457769981250010 133076007868242842) (.w4 248476474879578358 224412769421565914 229197985766249058 140115386092820902)))) (.seq (.seq (.seq (.w4 183736194895516982 289291531662073922 234406982227662042 162345419559575515) (.w4 145456856769962554 160761458169682838 407088066427687026 86066839047704578)) (.seq (.w4 94513978881937094 289291514565823042 231166489496723522 233560985346185586) (.w4 191062357014810434 234231121578236186 51721471547219006 222013613366378502))) (.seq (.seq (.w4 458452954829104198 183738097509532866 277472696674620006 289429370126536558) (.w4 144190150550819286 86063617860637742 229198054428055782 140115386092819150)) (.seq (.w4 234406982227662134 286372809458391570 14567887207340545 7388720286336446) (.seq (.w4 19218812772752998 173882135418057446 92396968033457254 169243729766582846) (.w4 234827652854256334 165759463383046706 162449062360980541 254109569099698290)))))) (.seq (.seq (.seq (.seq (.w4 9641692940114999 8233454775905162 173882110033723394 106189684148868026) (.w4 147149674970419846 91554252676599898 367544646158984302 234827669987071286)) (.seq (.w4 148025736651151922 191616760086074709 89584318489633526 144334049103384686) (.w4 137437276502432106 367541008431124366 286338002959143714 191058135011890538))) (.seq (.seq (.w4 148027806911109402 11058585157699309 506874823913571150 191621677486113274) (.w4 263254624045306626 253832110042456822 233560985344088426 235109140792808142)) (.seq (.w4 248476474700536370 226100605674396074 45121149605486498 300836932210065410) (.w4 185427063404167398 144189480406028374 192042167875215242 171348895029332406)))) (.seq (.seq (.seq (.w4 140108363851048046 235953565599470274 231168907523855138 88739876493662578) (.w4 88458010509513214 162343418104844790 192889483348483118 191062356766036610)) (.seq (.w4 234405186858587114 484491400275202143 282817289439347566 94508081940860418) (.w4 181767107210192650 169243673794252894 137435326589770222 168540308588931278))) (.seq (.seq (.w4 229198054501847078 88738862881379638 162343418104844798 226099291368004654) (.w4 234404173375676362 173881169372024927 105769370045324362 282817091873084038)) (.seq (.w4 271978346849178726 100285534560394654 147430106199822006 91131400048282522) (.seq (.w4 162624875854630670 179377675033317894 286338002959143022 229197985766249162) (.w4 284927239368677798 192887932818364946 367541008431125174 286372757909607734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 262830053517757989 94369629293585574 262865504258170786 255090964853499657) (.w4 73076804230218 263261319786861062 224272023370931226 172197486150097130)) (.seq (.w4 364589094414651430 234406982104977078 447335805448527163 254806088281686018) (.w4 308853643165110934 263254778499244090 165584503584266462 235109140608258762))) (.seq (.seq (.w4 165724279010957874 282815043149701066 94368680108304506 262832866623299490) (.w4 231027573131120310 367544706344229290 263291809819333942 84020349568549)) (.seq (.w4 167415018463368518 290280495198048482 223991746609218082 169241882985306342) (.w4 235953574189273806 286335477562546742 183733708116791334 364589094663560494)))) (.seq (.seq (.seq (.w4 191055416349494966 248615653083257114 229198054485596522 274340584205000610) (.w4 89303242883796330 105072739359071274 30055487667248182 364589094566040678)) (.seq (.w4 248615653078666018 229197985766250726 168959630538512806 172203533464182746) (.w4 284929945218256934 120831505963260422 85077333439646402 192182901078040486))) (.seq (.seq (.w4 353889562160468630 361775435767949702 102390407714119494 233560770589428434) (.w4 235951555493698034 165727147986195818 45110769772204070 179373178393926970)) (.seq (.w4 226418587870238006 139830449386103353 255091591889193683 147145959782818362) (.seq (.w4 102391034852485162 173884416096537066 165584503584266462 286898526251061058) (.w4 284927484366361190 226100605627994118 505148939764177414 261145163506976558)))))) (.seq (.seq (.seq (.seq (.w4 18514704506486894 367541003910977826 234968390287824182 168539028777146898) (.w4 167556013778608090 132402831926532387 484490309049320841 30054362235339970)) (.seq (.w4 192887894101267150 132372238576984010 284927239341416410 226100605803240762) (.w4 85090596272839174 31045520428172682 314908795470025706 88737720305651238))) (.seq (.seq (.w4 271842243565521450 226381857203494910 165584503584266462 165724279009776334) (.w4 286897409692468482 263258167257927566 234405186898700494 49329797959555363)) (.seq (.w4 45112251427927262 16818132052410874 332915845472366323 311531224696690006) (.seq (.w4 422846700767876198 70465394509386 16396434952617990 166425131721490938) (.w4 132372238576982306 137435326529737314 226100605591431374 234827669987073954))))) (.seq (.seq (.seq (.w4 286898513415313970 226419468283224010 423979425614992725 127018291368501078) (.w4 326723584760031554 30905818010420618 282817289324134926 94512578649331962)) (.seq (.w4 263254559568238846 233418289295855654 284927320973056498 286899256483713730) (.w4 226100605803237990 505147286312262150 17240361663273106 252977780682465246))) (.seq (.seq (.w4 49901410721662330 30905818010419406 93668385722139150 228914689662323322) (.w4 284927320973056422 235109140669338306 286339175506711914 172200209047294622)) (.seq (.w4 367543005532592498 263291809819333942 633724778133525 70299279791423978) (.seq (.w4 165587626149747734 70590153955862 166708672629125814 77206307423623686) (.w4 76774917759250086 207722690 0 0))))))))
def a23 : List (Nat × Nat) := [(1585,2341937547895066642172106364476085184478564263017455116292),(2038,8966040960010363338756),(1177,8966040935271351459844),(655,85836869409371920829489169),(2034,8966040934171168997380),(1867,73449807562445688428290187),(1805,6133031635231988008754084565988783678317527056),(692,3371681023839380188327656019789402308481939122654980472848),(940,5172616155800020784133890393890958),(3004,26217625973673608497682390251927067836124303171588),(1223,9408933965010593120260),(1870,73449807350750112494510084),(51,1275140313750684884117326232536973011120647306962748448775),(1584,14798557496772110980206425620993410509272019952809850573732296333841399815)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73253886518965325 280421676811235754 234825728679151566 49192869853600282) (.w4 387346984792556806 192182647563291754 284927239251100866 191062356903796698)) (.seq (.w4 223038882407717146 89588707909249169 361768838501566954 223004024327965650) (.w4 173882857000735790 168393472289210574 73536843097510586 71891361924946))) (.seq (.seq (.w4 233277551855743670 284927320973056498 168539028776882882 167697455640682458) (.w4 229196254919984390 191062356964743398 166711588911520026 183734103339337263)) (.seq (.w4 96902002399584622 168684920102652394 284928875723958478 185395646902899534) (.w4 271141923369452610 89300670198386082 233283427257748322 191055416424602098)))) (.seq (.seq (.seq (.w4 168399304844058530 97043018821314603 182892736594260058 185429700678456658) (.w4 361769650274506070 233281576077693618 168964050062350826 226100081652869326)) (.seq (.w4 289431517622076803 183738012047969866 74381453130139682 633342380541502) (.w4 29203932952068102 169242677580859342 140109338868390374 226100605595361186))) (.seq (.seq (.w4 2900398272715799 29070990804589570 50032179258000062 252984824447436170) (.w4 18230978843314970 55666768345498106 137435326529737314 235953574189277090)) (.seq (.w4 286898513415313974 45252220226441830 224272182208830646 226100605803239850) (.seq (.w4 120367436894378502 330108706280247554 139831991490782106 96900550426431342) (.w4 224272023507110378 140108363851045146 465598484290276130 261280038337588234)))))) (.seq (.seq (.seq (.seq (.w4 192179748563653270 223990668557229582 137435322231363818 165724279010955150) (.w4 172200209271826638 286896430421711078 228911223701049386 191058135011891622)) (.seq (.w4 226101928472813474 88738652414976467 167419335116657742 223997304567437498) (.w4 140108363847506154 65091898101271330 286753326188396550 29062293539338350))) (.seq (.seq (.w4 224270442827547910 248618079724311530 229198054485596522 165723510237103662) (.w4 286339115377565658 236094036758964430 29766002471540074 138666840816816902)) (.seq (.w4 144194024600179150 270748186497716938 271978192129171613 147573042713140670) (.w4 169380515827486590 396673839075266446 169246126456116566 261280038337585098)))) (.seq (.seq (.seq (.w4 103937343364862614 367541008372929358 137438191325877558 248615833552494498) (.w4 231027740616492590 258611021259808730 231168168867468062 261289221148548355)) (.seq (.w4 137433329294969374 191062356903796642 55669263797656890 229198054485596522) (.w4 226101928472813530 501807776279469315 74381452733649662 65091107692414526))) (.seq (.seq (.w4 506866070781756238 261284994795117842 179370364865680314 169382732095753578) (.w4 168964050062348098 192887932817578514 45252220226441830 367542795030699190)) (.seq (.w4 100283494400070966 234405272671951770 286900364581869990 455085811059233414) (.seq (.w4 192178769134159046 257487225872908294 138423619992883970 138982536943445158) (.w4 144338498541128230 140108363851043530 192887932818364946 45252220226441830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 367542795030699190 145601687087815994 231027572951423898 226100605674396074) (.w4 365120434607431586 65128001521398406 168956860394052865 172200209047297994)) (.seq (.w4 367543005532592498 226106979359462710 88739244037741062 167412467463955002) (.w4 223984599893751878 234403340093823206 154884394469659342 144194205044117974))) (.seq (.seq (.w4 43137348177433702 29062293539331330 100279903969285098 231027572951423898) (.w4 234829194612641602 286899256484764186 172200209047294566 367543005532592498)) (.seq (.w4 263256625447245110 365851505635657263 140108363850389698 30897185282396774) (.w4 183737393372531818 55662623854101334 224272087737116878 234405281475402154)))) (.seq (.seq (.seq (.w4 144329543863931579 169243678281501466 166422579369315434 271834976457268122) (.w4 91690480373802150 192181178610813642 387384160918376310 229197985766249162)) (.seq (.w4 234969932098509222 192887932818364946 111822834581574478 79456273640296638) (.w4 326477341320355854 221319860433001533 28091777120673722 45252220166539222))) (.seq (.seq (.w4 213706892968766 270957451185162042 145596159609082318 218362444719655714) (.w4 15138786987684510 456491120894607466 326440606437279346 387385127300306262)) (.seq (.w4 150805366390199274 173886748342291562 30892808583320678 263251170784510806) (.seq (.w4 165584503583999238 169384617637647050 234829194612641602 192887932818364954) (.w4 191062356903796698 258613873182185754 231168168867468062 45286322244852251)))))) (.seq (.seq (.seq (.seq (.w4 128712149160495797 352200656459996626 234406982225700550 112102552917056022) (.w4 18512285281785958 234968390402512998 252810372535622162 179372873228816890)) (.seq (.w4 223988804417822162 112102552916664226 268605260149988819 169241882938253974) (.w4 234827670034124686 45392897475548522 184301348123253658 231027573166774810))) (.seq (.seq (.w4 234405186898700494 224272182208830646 139550626993379754 181770250981018074) (.w4 49328990062449274 83809193879863822 170228716142143042 15139938284414198)) (.seq (.w4 456491120894607466 224412760634492486 168959630538510946 165723535980435990) (.seq (.w4 45391261201402494 184301348123253658 231027573166774810 172058479557290190) (.w4 65091094853386722 224272182208830646 235953604302018986 297491019436725610))))) (.seq (.seq (.seq (.w4 150809115810014269 32450181045093930 165578219884184018 168964050062349006) (.w4 45392983436630550 184301348123253658 231027573166774810 7395618181556430)) (.seq (.w4 212809233662434 12603205940348730 79448741436391434 234403537530724366) (.w4 169245907160728998 229196254919991242 18548050558785766 374442277840428169))) (.seq (.seq (.w4 311526040644682194 84091214242448934 489414626504812218 83114298073221334) (.w4 297448683789288870 33145205420525614 172053565936959970 140109338808488546)) (.seq (.w4 235953565599473570 165723535941376566 45254689608245194 286900544926848102) (.seq (.w4 191062356964612458 172200209223457050 234862738385607026 407088087917203309) (.w4 283415282008006518 368665735688948261 264478598 0))))))))
def a24 : List (Nat × Nat) := [(858,1379400901296461705338772214424429779216469021561039749150),(738,3334890655088882871719623454534775449870116715126459711504),(462,86070109189977122858208461778380619780),(206,3150976971144202759937585039082880369108710774939786199054),(2319,47136238019064458568058676045895552748370524471300),(605,952338377324792914727531555634201674543412497099784380817064207239766837148352516),(1670,8966040934168954003460),(321,73449807548928292476412043),(1668,601700821669707918571439751172),(2013,5132051336592680540790649217458316),(2017,4929138101921273821500384077774987)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234821815992783849 137435764722701654 367541008431128482 226101949957346614) (.w4 373035760834157062 376125161891893894 185425869444165822 88459208936983226)) (.seq (.w4 131945430537539138 255090552461923006 99998390308774610 226522040745924830) (.w4 233701727127411050 165723535892221762 184299162208111230 172056692940151322))) (.seq (.seq (.w4 42997289115125134 226100605803239954 224272182208830646 235953604302018986) (.w4 167590317684757866 170229579267778209 140109338937990706 55380788263823011)) (.seq (.w4 191615063269509154 169382732093264106 226100605591431374 17812261575434146) (.w4 255094838909541274 347977698501265950 165584503584008114 165722586789124458)))) (.seq (.seq (.seq (.w4 184299162208111230 16959093099797018 65091094875407922 191062356968146118) (.w4 229196254919989530 236095875042318566 234403451733613106 91554256746879539)) (.seq (.w4 235951873506874010 165727148094590786 235107598735190222 127409813138381082) (.w4 128988702071523826 112102552791492846 482662031717206811 352196009190557750))) (.seq (.seq (.w4 70375187089206 508274961807771030 186695865397871098 168818643937203350) (.w4 169240684597939782 231027581702707626 140109338868521454 31878349086990242)) (.seq (.w4 226100605803238726 119415825689775623 100283047555170810 191615063323513466) (.seq (.w4 127446263497036542 88456245307052486 169241882861046314 168960523978873194) (.w4 258613873143519766 231168168867468062 179371236830808702 184302941692955418)))))) (.seq (.seq (.seq (.seq (.w4 137438912824154650 234827627036745634 234405186898700494 94087905229966855) (.w4 181767588099596130 293101356590109518 17815440592012682 90853635948086538)) (.seq (.w4 179371236844051870 234827700012518170 235107598645267570 165727130809736374) (.w4 192887898458759130 228916579447937254 233701727127411058 284927320943301326))) (.seq (.seq (.w4 226100605803238082 86631978399799814 50045570995396746 4724947234391994) (.w4 14566332192718854 42863337688334758 165582905911481446 284927239368676042)) (.seq (.w4 166568703924180986 17804677613294202 231027572992973722 191062356962908586) (.w4 493467681048172826 56514835702810834 86069042238783490 45388383517349206)))) (.seq (.seq (.seq (.w4 228914603702164378 226100605803239846 216109004197534214 166568703924312114) (.w4 231168168867470518 335168753486829815 217938574218305478 88457738805549110)) (.seq (.w4 271839060900515678 32445598314990146 231166489530663814 140115386092820850) (.w4 234406982227662134 329396355809976263 410886947857043110 88737720244702758))) (.seq (.seq (.w4 91974721279167018 170086836253954894 49899684092642682 223985097897082882) (.w4 169246843617745130 215966832207141358 112102552853484906 258607761381595382)) (.seq (.w4 137434433106939570 231168168867471266 226100605803234506 91980088928606726) (.seq (.w4 89306945140495182 7390421211742330 132222876869787786 165585899471316234) (.w4 229197985766249162 169384699246352806 192887322914396138 224831558746051198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137434433106939570 367537267403595682 270187946748745014 132227313539162697) (.w4 17803878771528526 224412769421562502 229197985766249058 224831558931388838)) (.seq (.w4 191055416170319538 234406982145087770 31885091078115998 171072264851098014) (.w4 127446263497035266 88456245307052486 165580427536173610 137437289389691594))) (.seq (.seq (.w4 191062356906811298 168539028759582714 160130977459541094 386113305818374001) (.w4 253230553641846158 211331770287658 42864579138756466 4301501278815110)) (.seq (.w4 211254415787570 86632868394378506 173882135641399154 183734099014519350) (.w4 270151473810188318 132371500009983662 165584499237391474 169384561805169354)))) (.seq (.seq (.seq (.w4 191055416424599362 216109004197533978 94510341039265130 4262453538135970) (.w4 50033880339786786 234403339889344722 171209762710067178 237222122879524022)) (.seq (.w4 358398938656218010 7388724594673226 229197985766245274 215965951678945702) (.w4 166568703924180990 255089405750874782 87475184662157546 138568480657713358))) (.seq (.seq (.w4 94507995916732882 284927239365135458 290558151875433782 234403451710936282) (.w4 70807957379354 248614132589472962 173892881641708726 228916579375187530)) (.seq (.w4 140115386179983730 88739244958094698 223990556956892242 88457740205757782) (.seq (.w4 111537343676746266 191059835731645026 187823045341284930 226101928468484790) (.w4 150803833386600011 138568480531485742 90989485715558014 169241882985171478)))))) (.seq (.seq (.seq (.seq (.w4 168959549019593130 41596623058309758 111537279345567950 168538874209965158) (.w4 428301091446004230 276025383799688830 169380640414572082 138568480600263471)) (.seq (.w4 150803833081498066 173850633024377066 169241951605948626 284925929402077902) (.w4 14566336757830758 166564546347868138 168538873978099050 234405186898700494))) (.seq (.seq (.w4 248614128524235427 276480486199075774 231166489476010830 169384617637910890) (.w4 215404556476426446 284925929402078570 234407153986898498 7361972307958042)) (.seq (.w4 130539241239806874 407089049927094946 169382732023664482 211546466751134) (.seq (.w4 494838266790302 192885806857519526 111536188387824966 41596794940099138) (.w4 166565701696034010 137435988139381442 234405131099643810 86633249686657306))))) (.seq (.seq (.seq (.w4 100702335346083058 152354178898790866 166430852464312322 229198054479300170) (.w4 166568703878565698 367537220268132990 183736194895516982 234403430254059586)) (.seq (.w4 143346158128175386 87475304849416470 375282377876247878 162485942548500714) (.w4 130678990865764954 88737720237886658 274229944645782210 248618079747378466))) (.seq (.seq (.w4 56651930763330082 41593534974856290 94510366828863554 165584503584266462) (.w4 229197985766249162 137437285094594982 367541107213537166 166569970947134774)) (.seq (.w4 103942493046348267 132507053393383674 223987125313805394 137435326526331114) (.seq (.w4 248615833609243258 231029218141477818 231168319186737514 226101928472807990) (.w4 120685568353537919 96832186 0 0))))))))
def a25 : List (Nat × Nat) := [(710,42041906481667111316110878194596413579),(1370,1094487418721796100),(401,85408051062897721763315752221630783493),(2033,40379763009691562078256066745986326545),(2008,436951140043601342279897516715123801300997),(2012,19001439338606412884082110452136978594176379789317),(927,735051788018218397589310073262537614393404),(1658,8966040953963049386013),(991,40379864421735652028751786231147511824),(738,15018958384692913531176283696845661473133636949560894856800703367241515024)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 104184098792606601 132507319647537642 4714841569172374 167414790828261378) (.w4 30050625679858770 145595738594677862 173886589347105570 19211103117319066)) (.seq (.w4 224412760778408442 140108363851043426 191062356906811298 192887383043414298) (.seq (.w4 233421755443518394 224272341175441830 287426228566432114 12321241131459842) (.w4 26951231387533330 234405835528413622 212688955185130 215966729065407754)))) (.seq (.seq (.w4 103942500357609470 255089405704997562 4855578688033430 166706782935515142) (.w4 165584503584266462 169382732144387182 215968249459183426 59714475585902590)) (.seq (.w4 289568887835527458 49893267466821922 217937156839899886 248437657739268734) (.seq (.w4 68330677138301686 170087119465553774 23718491146629790 224274024613745406) (.w4 140108363906750890 166569416886919074 45107170324317378 183739914514531158))))) (.seq (.seq (.seq (.w4 191062356929090182 289609720088828186 147011677806339825 172334263580040822) (.w4 457051661529058266 269588081386784134 51449939419144482 633333743945394)) (.seq (.w4 138564894206132986 96619968827822590 255089474423032274 224412769421560342) (.seq (.w4 140108363851043426 53274222639388722 45107170324318062 42859871837559706) (.w4 228918220128591902 30054448333396390 166849899742437222 226100605803238762)))) (.seq (.seq (.w4 162312164789654218 145455168773360106 372615971817067566 60311436212112346) (.w4 219902344977127490 285064605308360874 167414791034316966 71994451630134)) (.seq (.w4 216110000471343854 169241882985173838 231027581702707626 284927320943301326) (.seq (.w4 289291793770025666 233421755202081414 191062356920566978 335841483636807962) (.w4 12314987912831266 287316404963704850 165585379763231606 166569408361206478)))))) (.seq (.seq (.seq (.seq (.w4 42855482398023710 308288193529289755 170231602296721926 444386331265014678) (.w4 58063643677765890 248614150159795578 224274016232082210 229198054485596522)) (.seq (.w4 23720930854245058 14847820078842598 282812900026947578 169241023937059306) (.seq (.w4 71994654659278 166567896535073178 367541557959660906 166851445923845430) (.w4 139123527842039275 192181440801608130 475764584931722730 308996742903170306)))) (.seq (.seq (.w4 233279037860809506 284927239368677870 289293528888971970 229197844030232998) (.w4 253117680652589482 233421755329483878 226100605803238762 173883973781756422)) (.seq (.w4 367541115709234202 192887881269581110 183773067321089894 370214900334399777) (.seq (.w4 248477896467484898 229198054350588334 226100605591431374 89302202418962338) (.w4 314904771058410042 56513992638828582 150803876018589734 212633505698862))))) (.seq (.seq (.seq (.w4 14426037127544834 166425140412095386 166568703878565774 283380797621473926) (.w4 289293528904960578 228916575216148326 137437212076218598 226100605803241378)) (.seq (.w4 110139725955701254 415254130943396522 140109334566473038 73222907914947774) (.seq (.w4 494292822591014 487868038897272778 191615037517540430 127441646301155170) (.w4 88456245267992870 255089474425653722 223989019304730158 233559026778052842)))) (.seq (.seq (.w4 166848568242936306 283380797621472362 289293528904960578 228916575216148326) (.seq (.w4 137437212076218598 226100605803241378 86068753492974086 262831303372512438) (.w4 30898907639521594 283380797621472362 137435326543235650 226100605803241378))) (.seq (.w4 282820811387901290 234405272835267050 166851347142482150 173882109822802151) (.seq (.w4 224268067557022618 231168448090280582 169384617637910890 226100605803241378) (.w4 230288869842819590 5307667776366 0 0)))))))
def a26 : List (Nat × Nat) := [(738,1833368943393730095192966916068022241874753428609947037449081944522768),(368,944121272447581094430726316155819938551932309804712837125),(187,5753722942278924865285294191442795485001392133),(1033,631422871171429596728181473422),(984,49331211389219043714842756056098354998410552115216),(1665,1094487418721796125),(1235,330787694267951500373316154053070059462661)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 42 then (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d24fa09f393e627ca4f908238f321ac42a1c5428a7814ee29d05348a5912ce246447608d9110e21cc43788510cca196831785fb0b0615f82b405610a7c14e8289850a06f20dcc18001f70394070004a001a else 0x287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe) else (if page < 3 then 0x28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e else (if page < 4 then 0x297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e else 0x29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be))) else (if page < 7 then (if page < 6 then 0x2a825500a9f153d2a7654e8a9c95382a6e54d8a9a95332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe else 0x2b0e5618ac295842b065608ac095802afc55f4abe157b2af455e4abc15762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad95592ab0555caaa95532aa45544aa8154f2a9a5530aa5954a2a925520aa395462a8a5510aa19542) else (if page < 8 then 0x2b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac49588 else (if page < 9 then 0x2c165828b0496082c0e5818b0296042c065808b0015ff2bfc57f4afe15fb2bf457e4afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba85748ae895d02b9e5738ae695cc2b965728ae495c8 else 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c else 0x2d9a5b30b6596c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c) else (if page < 13 then 0x2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce else (if page < 14 then 0x2e9c5d34ba6174b2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e else 0x2f1e5e38bc6978c2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f))) else (if page < 18 then (if page < 16 then 0x2f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc89790 else (if page < 17 then 0x3020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d0 else 0x30a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc091811)) else (if page < 19 then 0x3130625cc4b189431266248c489890311e6238c46988b31146224c441887310c6214c42188331046204c40187f30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230de61b8c36986c30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b26160c2b985630aa6150c291851 else (if page < 20 then 0x31ba6370c6d98d931b0635cc6b18d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a23142627cc4f189d3138626cc4d1899 else 0x323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x32be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f else 0x33426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265dccbb197532e865c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb09960) else (if page < 24 then 0x33c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899cf339c6734ce619cb33946724ce419c7338c6714ce219c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a2 else (if page < 25 then 0x344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a123420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf699ec33d667a8cf499e833ce6798cf299e4 else 0x34ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26))) else (if page < 28 then (if page < 27 then 0x354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a66 else 0x35cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6) else (if page < 29 then 0x364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae7 else (if page < 30 then 0x36d66da0db39b6636ca6d90db11b6136c06d7cdae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27 else 0x37606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc81b8f371c6e30dc51b8937106e1cdc31b8537086e0cdc11b8137006df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x37ee6fd8dfa9bf437e66fc4df79bee37da6fb0df59bea37d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd1379e6f38de61bcb37906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb1 else 0x38d671a8e349c6738cc7194e321c6338c47184e301c5b38ac7154e271c4d388e7114e1d1c39387070dce1b1c29384e7094e121c2338447084e0f9c1d3838706ce0d1c1938307058e0a1c1338247044e081c0f381c7034e059c0a3810701ce029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf8) else (if page < 34 then 0x396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8c39167228e449c88390e7218e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7238e271bce371c6d else (if page < 35 then 0x3a0073fce7f1cfd39f873ece7d1cf939f073d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839cc7390e719ce239c27380e6f9cde39ba7370e6d9cd839ae7354e6a1cd339a47340e679cce399a7330e659cca39927320e639cc439867308e609cc0397e72f8e5e9cbb397272e0e5b1cb2 else 0x3a88750cea11d413a8074fce9f1d3c3a7674e8e9c9d373a6c74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d193a30745ce8b1d153a28744ce891d113a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d01))) else (if page < 39 then (if page < 37 then 0x3b1a7630ec59d8a3b127620ec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d703adc75b4eb61d6b3ad475a4eb41d673acc7594eb19d623ac07578eae9d5c3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4a3a90751cea31d45 else (if page < 38 then 0x3ba8774cee91dd03b9e7738ee69dcc3b967728ee49dc83b8c7714ee11dc13b8076fcedf1dbd3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e else 0x3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f061e0b3c147824f039e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eeb9dd6)) else (if page < 40 then 0x3ccc7994f321e633cc47984f2f1e5d3cb8796cf2d1e593cb07958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f231e453c867908f201e3f3c7c78f4f1e1e3b3c7478e4f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78acf151e293c50789cf131e253c48788cf109e203c3e7878f0e9e1c else (if page < 41 then 0x3d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e67 else 0x3dd67ba8f749ee83dce7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827afcf5f1ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea7)))))) else (if page < 63 then (if page < 52 then (if page < 47 then (if page < 44 then (if page < 43 then 0x3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f123e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f771eec else 0x3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e) else (if page < 45 then 0x3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e else (if page < 46 then 0x3fe27fc0ff79fee3fda7fb0ff59fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13f9c7f34fe61fcb3f947f24fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae else 0x4082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02d405880ad014a028404e8099012a02440468089010a020403c807500e201a4032806100aa0124022803d007200d4018802d00520094010801d002a004400680090009fff3ffa7fe8ffc1ff73fea7fd0ff99ff2))) else (if page < 49 then (if page < 48 then 0x41168229044a088410e8215041a0824102820103fa07e40f681e903ca07840ee81d903aa07440e481c5038206e40da81b1035a06a40d281a1033a06640ca818d031206140c0817902ea05c40b6816902ca05740ac815502a205340a48145028204f409c8135026204b409481250242047408c8111021a042 else 0x419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab4154829d05320a54148828d05120a14140827d04f209d4138826904ca098412e825904aa09441268249048a090411e8239046a08c) else (if page < 50 then 0x42248445088210f421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41d683a9074a0e841ce8399072a0e441c68389070a0df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf else (if page < 51 then 0x42bc85750ae215b42ae85590aaa15442a685490a8a150429e85390a6a14c429685290a42147428c85150a1a142428284f909ea13c427684e909ca138426e84d909aa133426484c5098212f425c84b5096212a425284a1093a1264248848d09121214240847d08ea11c4236846908ca118422e845908a2113 else 0x434a86910d1a1a2433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431486210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285bd0b7216d42d885ad0b5216942d0859d0b2a16442c685890b0a160)))) else (if page < 57 then (if page < 54 then (if page < 53 then 0x43ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa435286a10d3a1a6 else 0x447088d911aa234446688c9118222f445c88b5115a22a445288a1113222544488889110221f443c887510da21a4432886110ba216442a884d107a20e441a882d1052209440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f543e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e8) else (if page < 55 then 0x45028a0113fa27e44f889ed13ba27644ea89d1139a27244e289c1137a26e44da89b1135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12a225344a48945128224f449a8931125a24a44928921123a246448a8911121a242448288fd11f223d447888ed11d2239 else (if page < 56 then 0x45a68b49168a2d0459e8b39166a2c8458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad115922b145608abd15722ad45548a9d15322a545468a89150a29f453c8a7514e229b45348a5d14b229445268a49148a290451e8a39146a28c45168a251442287450a8a11141a282 else 0x46568ca9194a328464e8c99192a32346448c85190231f463c8c7518da31a46328c6118b231546288c45188230f461c8c2d185230946108c15182230246028c0117f22fd45f88bed17c22f745ec8bcd178a2f045de8bb517622eb45d48ba1173a2e645c88b8d170a2df45bc8b7516da2da45b28b6116ba2d6))) else (if page < 60 then (if page < 58 then 0x46ee8dd91b9a37146e08dbd1b7236d46d88dad1b5236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d211a3a34646888d0d1a1234146808cfd19f233d46788ce919ca338466e8cd919a233246628cc1197232c else (if page < 59 then 0x477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d523a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8238f471c8e351c6238b47128e211c3a386470a8e111c1a38247028e011bea37c46f68de91bca378 else 0x47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347828f011dfa3be)) else (if page < 61 then 0x488090fd21f243d487890ed21d2439487090dd21b2435486890cd2192430485e90b9216a42c485690a9214a428484e9099212a42448469089210a420483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff else (if page < 62 then 0x49f293e127b24ed49ca939127124dc49b4933d263a4c6497e92f9257a4ac494c924d246248b490a91f923ca47448e691b5236246a48d291a1233a46648ca9191230245f48bc917522e245a48b2916122b245548a8914d229245148a0913d227244d4898912d22524494890911d22324454888910d2212441 else 0x4c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a26334c6498c5318262f4c5c98b5314261b4c2c982d30226014bfa97f12f0a5e04b9897152e1a5c04b4c96892cf259a4b24960d2c125814afe95a12afa5574a8c9509298a52d4a5894a128e25154a22943d28625064a069409280a4fb))))) else (if page < 74 then (if page < 68 then (if page < 65 then (if page < 64 then 0x4d0c9a1534226834d049a0533fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a6694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992932426474c8c99153222643 else 0x4d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a253442687) else (if page < 66 then 0x4e109c1d38327054e089c09380a7004dfe9bf937ea6fc4df69be937c26f74dec9bd537a26f34de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c7 else (if page < 67 then 0x6448cac19eba87b687eb319736a9db5e80c7fd46e28845968b2c1789288264aead59998280162d2aefd5b8a78a62dac1c15bb2e6f58f8d66595d31ea60f8a89d52fa7a15bd0b7a58562b585380c8156502e655b96b8a982eaf846030d6a5ad427184e2c9c51389a7124e229c3d387270d4e189c2d3852709 else 0x5332c3ed45e2ed45b16cf2d3cbafc654189e6d93a2ebb59b6a07d773279867eabae943baecd5dd2a491a25b1476214bef57fd2a576382aa7d5f9b0155118c22d83ba89e50dcbe4d813309e5e04a7ed7f830835986ceed410b0505c9aa9398e231e9677ca7b565eacab5320d629909ae4b5706a0bd3fa310b))) else (if page < 71 then (if page < 69 then 0x6076be657feb1785624cc6d97730275b74a2e578d2e425548abe98272e4950ba9e91793b28d641abb099e2a7e46b0ca5c5978ae5f6400a6bd3e7b3e6513ec2219da3104501e9ed9401b1f062cccd7d717a83e5090be69830ab9552b4a4dd4bf30bc54aaa0a578cb2c36332c869903aa746a34a3c9880b225 else (if page < 70 then 0x5fa6a00176eb01465aebce577eaf86517ca8b1516aa824f94cb9176aae68543ccf558e62e565250c75981f2a8d5780a9c95d7b1bb515cc7e5550b3d865c2ae8d85827a851bac5bd97932ce657ecb9d604b1ed65b2cbe546db2fa6612a66d8d7a8f84f54ca2d77a29ca5060ba3579d326f5ef0c431abf33d0 else 0x5c3ec8294552b3765d2bb058e4ab0b6186becd4c9a96364d8a71d3d8b011515ec1b94b4279252d4c0f571728f74ffcc899784302c543ea3d95552fa057d4a8a1a8bb2b351dea16995229b362a2b67d8bd321d6168cc558cb2f9d638aa2696eaaf6e5c58cc2d75232e851e2a601537a9b163e6cd599a5aa81)) else (if page < 72 then 0x5fceb20d48433475fdab6e53fd2e455b54b6a5759a9d6661acdd93f02dc6515aa3f15c5aa5a55cca53976ca94c6634d639a9baae765bcce3d54eabc85552aa99804333658c8a2456eb2a265452ad494ee2bbb4f6aa69170d320b510cc54d43928245112a9897242935531aa591461aafb552acb214312b6b else (if page < 73 then 0x67e2cfc19f7b3ee67dacfad9f533e967d0cf9d73aae525cc8b98972dae505cc0cf954d1a998532ca65d860ad7d5388a7099f029c55382cf7d9ef29a15344cf6d4e1b0be5c1cbe9d7332f485eacca3965daca459b4aa254fb2a375088cd11785a97a53eeb121605a9bd5652b82d616a8bb54eaa1ad614296b else 0x5dbcd08da11342161a8d081a0fb41e683ad071a0db41961a6d061a0bb41661a4d055a0a341361a2d04986830cf6822d041a07b40e681ad031a05b40a6812d021a03b406680ac339866b4046806d009a0033ff5d4acff99feb3fc6198cfed9fd30cb6194c32574cb0c767f2cfe19fbb3f667e8c3159f9b3f2)))) else (if page < 79 then (if page < 76 then (if page < 75 then 0x5f42d14d7cb2f9c61cac391a29345161c4d141a27b44e689ad131a2530e061bec379a24b0dd61b8c36d86d34485ec8d11da2330d9688ad111a21b44261b0d105a20343e687ad0f17a0b43b61aec4d1a1d34396870d0d9a1ab4346866d0c9a18b42f685cd0b5778b42c6856d0a9a14b428684ed099a12b424 else 0x68eec2bda3b302268e8d1cda3930f76012d1c587b34705ffed1bda37346c68d6c3d57f030f468d0c3cda33b46661e4d1957f5b0f168c8d1897f630f061dcd185876b0ec68c0c3ada2fb45e68babf41a2e30ea68b6d1697d82fa961d2d1657d2345868aec3a1873b4565f4abf457e6afc861ccd1557e1b454) else (if page < 77 then 0x6946c4a9a5134a16940c45da4fb49d6938d26da4d34996930c4ad88cb1056154d25da4b34956926d24985c3491616ac1eda47b48e617ac2b9a46b48b6914d225a44309d690ed219844b4856908d20d850307f6118c229a4134816900d1fda3f308d616ed1f5a3e307e68f6c28584330786138c1e5a3cb478 else (if page < 78 then 0x69a0d33da67317d699ad331a65b4ca6304d325a6431236244c539a63b4c66236d31589734c46986c475a6134c1697ed2f9a5eb4bc6976d2e9a5cb0f96292c529a5bb4b6696ad2d1a59b4b26962c4bd87e31296230c3fd87eb4b0695ed2b9a56b4ac621cd2ad88d313f6954d2a589434a8694ed299a52b4a4 else 0x639ec6b58deb34f69e8d3cda7934f169e0d3bda7731a069dac755a76319d69d6c67da7531c06342d3a58d3b4e862a4d39da73315a62eed3958be34e469c6d3898af34e169c0d379a6eb18369b8c6218c3315469b6d369a6cb4d862c8c5758c0b18a62fcd35da6b315f69aac5958c8b4d469a4d3458c63179))) else (if page < 82 then (if page < 80 then 0x64b2c96192935186530c8ed94b323e64e2c915a8b351564d6caeda8a32316a26d449944b2c16a22d441a87b50e645ec97d92f350d6a18d42da8535096a10c989a83b5066a0ad411a81b5026540d405a8032bc69fed3f991eb22d69fac8a5a7e34fb69f4d3e5a7c32226446d3dd91031936330c719a7b34f5 else (if page < 81 then 0x6a8ccc15aa2b5446a86ccf5aa135416644d501a9fb2a36a7cd4f5a9e32366a76cac9a9d3539655ed4e1927b2a86504c8fd94e35356a68d4cda9932ae6a62d4c1923352f6a5cd4b5a96352b6a54d4a5931b2406a50d49d95eb2336a4cc8c1a92b5246a46c909a90b5206a3cca2191a351d6a38c951a8db519 else 0x663ed599ab2b33b662ccb819b2356466d4d58dab133596ac2cd4598e35606648d57d9a1b2f86abccce19ac355d66c4d571aadb31e6ab4d565987332966decd15993b3636672ccd1988b5576aacccadaaab3466aa8d54d9b735516aa0cdadaa7b30f66c2cc759b2b54e6a9accb1aa6354b6a94d525aa43547)) else (if page < 83 then 0x5290b2bd6d2aa866b4ece4d9cab577673acde19b8b3856af2d5d99bbb3a66710d5e9abe338266e6cdc19d433a76746ce2dabdb37c66feced99d7b5786718ce799c533ac66f4ce39abeb380670cd5d598bb3686ae8d5cdab9336c6674cb19969b5716ae0d5b9ab6334966a0d5ad9b4b3146ad4d5a5ab43567 else (if page < 84 then 0x5660a8e1748aecf5426b0756c927e7651eab51a5c2c1f59109e7d7a4aa485022c26d50c28965c4aa7e55102c8f5fc4ade14032c3e5c1eb5fd4f32db0506ea0e56d6280d5dfca2c16c0324c5c38a5295a12c2e570eb7e94f52e375f76c4ddac235a05264b7ed40729f25bf2b331523ab5956b4aef56c62a21 else 0x2c575c0aad715c6a83f51e8a999591af605eb8bdd548aacde5494a3154f0b09350a4a54956f3340)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10116 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10116)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 21, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5397) : wantedMask i=outRhs i := by
  by_cases he0_42 : i<2688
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
    · by_cases he21_31 : i<1984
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
        · by_cases he26_28 : i<1792
          · by_cases he26_27 : i<1728
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
      · by_cases he31_36 : i<2304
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
            · by_cases he34_35 : i<2240
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
        · by_cases he36_39 : i<2496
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
  · by_cases he42_63 : i<4032
    · by_cases he42_52 : i<3328
      · by_cases he42_47 : i<3008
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
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
      · by_cases he52_57 : i<3648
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
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
    · by_cases he63_74 : i<4736
      · by_cases he63_68 : i<4352
        · by_cases he63_65 : i<4160
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
        · by_cases he68_71 : i<4544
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
      · by_cases he74_79 : i<5056
        · by_cases he74_76 : i<4864
          · by_cases he74_75 : i<4800
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · have h := outPg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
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
        · by_cases he79_82 : i<5248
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
          · by_cases he82_83 : i<5312
            · have h := outPg82 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases he83_84 : i<5376
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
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
