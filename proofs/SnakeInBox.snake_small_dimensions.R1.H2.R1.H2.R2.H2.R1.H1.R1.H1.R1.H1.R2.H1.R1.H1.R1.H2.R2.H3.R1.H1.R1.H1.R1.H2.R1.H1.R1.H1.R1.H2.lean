import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x32c0c803140c402f80b602c80b002bc0a702880a1028009a0254094024c0920244090022c08a0220086020007a01d406f01b406c01a8062018005f017405b0168055015004d012c04a0124048011c0460114044010c03f00f403c00ec02e00b002b0094024006c01a00640180058014 else 0x5b016b0590161057c15e055c1450510142050413f04f413b04e413704d013104c012f04b812d04b01270494124048c11f0470118043410c042c10a04241080414104040c10204040ff03f00f503c80f003a00e703980dd03700db03680d903600d703580d503500d203440d0033c0ce) else (if page < 3 then 0x84420c0828203080420007f81fd07e81f907e01f707d01f107bc1ee07b41ec07ac1ea07941e407881e007541cf072c1ca07241c707181c307081c107001bf06f41b006941a4068c19a0664198065c1960654194064c192064418e063418c062c1880618184060817b05d817205c016e else 0xbcc2f10af82bd0ae02b20ac42b00abc2ae0ab42a60a942a40a882a10a8029f0a7829d0a602970a582950a482910a402850a1027809c026f09b826a09a42680990263098825e09682590960253094824e092024208fc23e08f023b08e423808d423308c022a08a4226087c21c0864218)) else (if page < 6 then (if page < 5 then 0xe683990e5038b0e243880e1c3860de83790de03770dd83750dcc3720dc43700db836d0db036b0da43670d943630d8035f0d783510d3c34e0d3433e0cf43360cd43340cc83310cc03280c9c3260c943240c583140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f80bd82f5 else 0x11204461114443110844010f843c10ec43a10e443810dc43510cc43210b442c10ac416103040a10244080ff03fb0fe83f90fe03f70fd83f40fc83f10fa43e30f683d70f583d40f4c3ce0f303cb0f243c80f1c3c40f043c00ee43b80edc3b50ed03b30ec43b00eb83ac0eac3aa0ea439d) else (if page < 7 then 0x141050313f04ee13b44ea13a44e813984e4138c4e213604d113344cb13284c913084c113004bf12f84bd12f04bb12e84b912e04b512d04ae129c4981250493123848d122448811f847c11ec47911e047611d447411b446b11a8467119445d116c45a11644581158453114844f113044a else (if page < 8 then 0x17985b616d45b416cc5b216c45ad16b05ab16a85a916a059e164c59216445901614581160057a15e457815dc57615d456d15b056b15a8552154054e153454c1528546150053e14f053a14e052d14a45231488521147c51e14705191460516144c50f143850d143050b1428509141c505 else 0x1ac86b11aac6aa1aa06a71a986a41a646961a546941a4c6911a406891a186841a0c68019f067719c066e19a0665198c661197c65d196c65a19606571954654194c652194464c192063218c463018bc62e18b462c18a8628189862018785f717d85f517d05f317c85f117c05ee17b45eb)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1e487911e307871e147831e087811e0077f1df87791ddc7761d907631d887611d8075f1d5c7561d487351ca47261c8c7221c8071d1c7071a1c647171c547141c4c7121c447091c1c7001bc06ef1bb86ed1ba06e71b986e51b906d01b346cc1b2c6ca1b146be1aec6b91adc6b61ad06b3 else 0x21c487021bc862218085f2140848211c846211483920e083720d883520d082b2028807201480120007fd1ff07fb1fe87f91fe07f71fd87f51fd07e51f907e21f7c7dd1f707db1f687d91f487d11f407cf1f387cd1f207c71f187c51f107c31f047bc1ee87b91ea07a11e8079b1e5c793) else (if page < 12 then 0x250093e24e092f24b892d24b092b24a891d246c91a2464918245c914244890d241c90424048fb23e08f423c48ed23b08eb239c8e4238c8e223848e023748db23688d923608be22f48bc22ec8ba22d88aa225c891224088f223488c222c88a2224888221c884220c882220487521cc872 else 0x2828a0728189fa27b89ed27b09eb27a89e627889df27749db27609d727149c127009bd26e49b826d89b526c09ae26b09ab26a89a926949a0267c99e267499c266c99a26609972658995265099325f497725cc97225c096f25b496b257495c256c95a25649572558955254494f253894d)) else (if page < 15 then (if page < 14 then 0x2a1ca862a14a842a0ca812a00a7f29f8a7c29e4a7829dca7429c8a7129c0a6f29b8a6c29aca6a29a4a68299ca662990a632988a602970a5b2968a58294ca50293ca4d2930a452908a4028fca3c28e4a3728d8a3528cca3128c0a2f28b8a292888a1e2850a122844a10283ca0e2834a0c else 0x5045410503940d503140b5029409502140750194055011403500940150013fe4ff53f94fe13f74fd93f54fd13f34fb93ed4fb13ea4fa53e84f9d3e64f953e44f8d3e24f853e04f7d3de319cc65318cc5f3174c5930d4c223034bf72f0cb932dc4b4f2a9ca8f2a38a8d2a30a8b2a28a89) else (if page < 16 then 0x52f14bb52e54b752b14ab52a94a952a14a752994a1528149f52794965215483520547f51f147b51e947951e147251bd46e517945d516d4585151453514944e513544c511543c50ed43a50e542e50b142a509d4265095424508d4225085420507941d507141b506941950614175051413 else (if page < 17 then 0x57255c8570d5c257015bb56e95b956e15b256c15af56b55aa56a15a1567559a56555935635587561958255f157455bd560555d549551d5455511529548151c546d515543150a54014ff53d14f353c94f153b14eb53a94e953a14e753994e553914de53654d353094c153014bf52f94bd else 0x5acd6b25abd6ae5ab56aa5aa56a55a9169f5a7969d5a5d6965a4d6925a1d68059f567459cd6725985660596d6585935649590d63e58ed63458cd63058b962d58ad628589d625588961b5869619583160158015ff57f55f457bd5ec578d5df57755dc576d5d9575d5d657555d357395ca))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x5d857605d7975b5d617575d4d7525d457505d3d74d5d297475d197455cf573c5ce57365cc57305cad72a5c9d7265c9571f5c7971d5c697185c5d7115c3970d5c2d7095c217075c0d7015c016ff5bf96f95bd56e75b956e15b796dd5b616d75b596d55b496d05b2d6c65b056c05ae96b9 else 0x61e587261ad86a619d85c616d859615d8546145850613d848611d846611183f60e183660c583060b1828608d8226081817604180f60198025ff97f15fb97ea5f9d7e35f817db5f697cb5f297c75f197c05efd7b25ec57ad5eb17995e5d7845e0d7815df577c5ded7765dcd7675d99764) else (if page < 21 then 0x66a99a766999a566919a3668999f6675999664d991663d98e663598c662d98a6625986660997865d597265c59656589961655d94b652593464b5918644d912643590763dd8f363998de636d8ce63358c962cd8b262c58ad62a98a562858a0627d89a625d8966239888621188061f587c else 0x6e31b876e0db7a6dd9b756db5b6b6da5b666d81b5e6d65b326c9db166c25aee6b9dad16b1dac16af9ab76ab9a9c6a35a7d69d9a7369ada626985a5e696da4f6921a4068fda3768a5a1f6875a1c6869a156851a12683da0768159fe67d59eb67899d767599d167359cb66ed9b866dd9ad)) else (if page < 24 then (if page < 23 then 0x7461d13742dd0a7415d0273d9cdf7341ccf7315cbe72cdcb272b5ca1726dc8171fdc7971e1c66718dc627155c537145c477105c4070fdc3e70d9c3570c9c2970a1c217081c0e7031bfd6ff1be26f51bd26f45bd06f3dbce6f29bc96f21bc66f11bbd6ef1bbb6ee1bb46eadba56e85b8d else 0x7a11e827a05e7479c9e6a799de657989e617969e577955e537939e4d7931e4b7925e4878f5e3c78dde3678cde3078bde2d78ade267895e237885e1f7871e1a7861e117841e0c782de0877e5db676cddb276c5dad76a1d9c765dd947645d8b7611d8375f1d7875ddd737595d517525d24) else (if page < 25 then 0x801e0047ff5ffa7fe5ff47fcdff07fb9fed7f95fdf7f49fbe7ee1fb67ed5fb47ecdfad7e9dfa57e91fa37e89fa17e71f9b7e65f8b7e25f877e01f7f7df9f5f7d41f4d7d25f457d0df3e7ce1f317cbdf267c95f247c71f187c55f0a7be1eed7b3deca7b11ebd7addeb67ad5e9d7a61e92 else (if page < 26 then 0x82ee0b982d20b282c60af82b60a8829e0a5828609f827609b826a097825a091823608b822a08982220878216081820207d81ee07a81e607881da07481ce07281c607081be06c81ae06a81a2067819a0658166058815e054814204b812a04080d603380a6027807201b804a011803200a else 0x85ce17285c617085ba16c85aa169859a162858615e857215b8556152853a14c850a13e84f213784be12c84ae1298466117845610e842e10183fa0fc83e20f783ca0ed83b20eb83a60e8839e0e583920e283860e0837e0de83760dc836e0d883520d383420cf83360cb831e0c682f60bc)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x8a862a08a7629c8a6228c8a1628389f22718992259892a23888d623488c622c889e21c8856214881e206880620087de1ea87961e187721d8874a1d187061c086fa1bd86e61b886da1b386c61af86ba1aa869e1a48662193862e188861e184860e181860217f85f617a85e617885d6174 else 0x902a40890164038ff63fc8fca3ed8faa3de8f663d78f4e3b18e7a3998e5237c8dde3748dbe35a8d623558d523478cf633b8cce32f8cae32a8ca63278c9a31c8c5e3168c563148c4a3108c3a30c8c022fe8bf22f88bd22f28bc62ed8bae2ea8b9e2df8b762dc8b6e2d78b562c08aae2a3) else (if page < 30 then 0x936e4da93664cf933a4cd93324ca93264c693164c4930e4c092fe4be92f64bc92ee4b892c24a592924a2928249f927649b9266493924a48e923648c921648291fe47d91f247b91ea47791da47291c646f919e461917a45d916e455912244390fe43990d6430909e4259062413904a40d else (if page < 31 then 0x958655f957255a9566543950a53f94e253794da53594d253394ca53194ba52d94ae52a94a6528949e526948e5229486520947651c946e5199462517945a50c942a50893fe4f793d64f493ce4f293c64f093be4ee93b64ec93ae4e993a24e7939a4e5938e4e293864e0937e4de93764dc else 0x984a611984260f983a60c982e60a98125fe97e65ee97a65e797725d297465d097365cc972e5c997225c396fe5be96f65bc96ee5b896de5b596d25b396ca5af96a65a596925a3968259f967a59d966e597965a5959652593964258f9626587960657e95ee57995de57595c656f959e565))) else (if page < 34 then (if page < 33 then 0x9cf67359cb67299c867139c467109c327089c1e7029bea6f59bbe6ed9ba66e19b766d99b626d79b426cf9b326c69b0a6be9abe6ad9ab26aa9aa66a59a7a69a9a5a6959a4e6929a1e68599e666e996264a9916644990e63e98e663598d263198c262e98b662c98aa625987261b985e615 else 0xa13684ca12e849a116843a10a841a10283fa0f683ba0d6832a09a823a0228039ffe7f59fce7ee9fb67ec9faa7e59f927e39f667d69f427cf9f327c39f0a7c09eee7b69ece7af9eb27a99ea27a59e8a79a9e5a7779dce7729dba76b9da67689d8675f9d667569d4274e9d2e74a9d22747) else (if page < 35 then 0xa3ae8e8a39a8e5a3928e2a3828dca35a8d3a33a8c9a3128c3a30a8c1a3028bfa2f68bca2ee8baa2e28b6a2d28afa2ba8aba2aa8a8a29e8a2a28689fa276898a25a895a252892a24688ea23688ca226887a20e882a206880a1f687ba1de875a1ce870a1ba865a186858a15e853a14a84f else (if page < 36 then 0xa57295ba566958a55a955a54e952a54294fa53a94da53294aa526948a516943a50a941a50293fa4fa934a4c692ca4aa929a492922a48291ea47691aa466917a45a915a452912a446910a43e90da42e90aa426908a41e904a40e902a4028fea3f68fba3e28f7a3da8f4a3ca8efa3ba8ec else 0x29cba6ee9a9a64e964a58a95d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2311 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 7, refAt (2304+i.val)<10700 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2311) : refAt i<10700 := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
          · by_cases he25_26 : i<1664
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_32 : i<2048
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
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
      · by_cases he32_34 : i<2176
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5646, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2311) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5646, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228769554276099093 128427190908560398 125189185017029650 324474490746900302) (.w4 127864365643668234 239894606015439590 104540026125487678 152777525102449725)) (.seq (.w4 66219992693020302 124905949112112526 51166617676620094 128422977545765522) (.w4 131804688794722558 137715899534085738 142782535112658826 34279171343063714))) (.seq (.seq (.w4 127438300666727998 51200517833821766 157844590164511037 296047154488744738) (.w4 66079229440363822 82409756013431914 194149386046344162 137715899534085446)) (.seq (.w4 314344501143867218 101124118191738366 86490443061201962 210443655671257446) (.w4 297730158794186682 271136696344053566 142782535005446518 34273296001470002)))) (.seq (.seq (.seq (.w4 127438300666727998 255234691576958534 260758702455195054 303648417665851341) (.w4 41589351627292746 20759091160354254 34271139872833666 245385713123003942)) (.seq (.w4 314341082442829790 104501508858777150 244816796305562214 303785787889616546) (.w4 239894606015432830 53100689872850454 53416192682299166 285775731475159398))) (.seq (.seq (.w4 142782535005964094 127867440729103010 128573602074141414 260758638017186714) (.w4 303679650636832265 270571633374600433 65240087435349034 104501508839247442)) (.seq (.w4 324614932047007282 127580867791752770 237779858712763262 75056523861498634) (.seq (.w4 173744949906050170 127720093287909978 33995922589942698 180777327431713478) (.w4 142785670514155018 255228068644325258 228771426681032670 303645067524906510)))))) (.seq (.seq (.seq (.seq (.w4 303785787869957702 247631504196700286 314341082337581730 243553480248462910) (.w4 66085285490630155 137854665573599078 243553544501137234 303079303250415462)) (.seq (.w4 168392918094777842 112103914370436642 137997310088120302 324474069933297550) (.w4 65239258410982050 33003763744151467 33288129258660263 77818381533874))) (.seq (.seq (.w4 270852708717889366 101687270029333494 128007250448943838 127719826949868122) (.w4 138136484330537678 139967634925096798 142923276897690630 128573288541130238)) (.seq (.w4 101124118187281306 128986958449149834 126884116558848438 239894606015432830) (.w4 324614931981075886 63543668754455142 142778948772241142 244814688770629367)))) (.seq (.seq (.seq (.w4 278878314747467690 303645067496201738 51160411614809666 127588126122646282) (.w4 128286092772318078 117834024641307658 126599759609531354 51442698144650454)) (.seq (.w4 171912459201351194 280141803956015526 228773406660960238 127437862399446650) (.w4 274372434395860546 53551879233929410 634338793424318 24418712310710278))) (.seq (.seq (.w4 41878781085162582 127165862022545530 128285409768834478 245385713123140618) (.w4 126037741727059926 237785579504868106 60167116938060811 64817097369619355)) (.seq (.w4 275917063554141854 137861305784141142 142781371065110410 284895346080944086) (.seq (.w4 198934056967931042 245238906843890802 53552575069099870 45530018491860414) (.w4 774066954502198 24418716609216518 138000896493814350 142923276802005822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4293268863258110 211300808235682 34270078952608546 128566829049253262) (.w4 132231569885693094 129693557749517994 324474035454024506 324614957752589066)) (.seq (.w4 127156451749203538 239894305541656114 128007160453177255 117308512862937098) (.w4 203015847854674146 168401808802121514 128427190908558862 125750541497207662))) (.seq (.seq (.w4 131238019547336230 257060855977017658 64254521174202514 22871394759018106) (.w4 70379593728950 24562615170826262 172474537179546290 34137093724380118)) (.seq (.w4 25403247910132070 139826918910004766 324474555171671882 142923276802005822) (.w4 314341082446237182 129133966568394282 237779923029271562 270464602844340135)))) (.seq (.seq (.seq (.w4 33426706339667729 196685787614056083 71393346524826 137994664305295370) (.w4 101124118188986254 86483498081263130 270430973248346470 247631504269184578)) (.seq (.w4 17951849018759946 24423333795139546 142926708367360130 324479872331750050) (.w4 292355824531217214 33706643543492066 279860328908921542 142782186993688650))) (.seq (.seq (.w4 255237341594717694 127446993479995358 128994607653527046 239894481573187114) (.w4 290876460698373682 39903675827559201 271280444641183062 633320845411606)) (.seq (.w4 139823727651652538 140108441131224906 324614957657034710 101124118206684246) (.seq (.w4 239890968311831306 45852493471747634 127725483509747253 24559243785477234) (.w4 70384029210070 280146717272507630 45816806453218202 138001983008738982)))))) (.seq (.seq (.seq (.seq (.w4 142644933025795982 123929264959197146 101124118092906626 10204513832082970) (.w4 228771426712099926 128431211022590326 239894606015434322 243553480238894642)) (.seq (.w4 243274336315482022 128567580455012146 271134505862367366 128431211022590326) (.w4 127867496673125382 239894606015439590 237779923216174678 22735019893825446))) (.seq (.seq (.w4 228770382902002378 121528889504112578 66360060144065158 124350541193088550) (.w4 137860158771503478 127864369838624586 239894606015439590 237779923216174678)) (.seq (.w4 169104640598319014 257479237124556002 132085888793772598 169104640591365070) (.seq (.w4 142638460248858470 36386186879796174 270853129869402098 228769833247907350) (.w4 13022570739605666 127446426442597162 285067805020200454 243553780712672850))))) (.seq (.seq (.seq (.w4 324614957804752554 239894305541656114 64817037531192855 181771706951599438) (.w4 13026487746365574 34278548717109250 132086052230991398 301393293541314210)) (.seq (.w4 245385713114750886 127867440729100246 239894606015439590 285106223685373526) (.w4 128567576187313681 127582894972277250 34419887358417790 128426302038412786))) (.seq (.seq (.w4 278878314872245922 13025538737376818 324479142068290346 324614957789546278) (.w4 285494006597261926 142638219693725982 270822125362941914 127445808085665918)) (.seq (.w4 109564325837218166 128426791595606018 131809903021596734 243556125766782570) (.seq (.w4 127588126122646334 285065747834674046 290454248242875990 494172535988169) (.w4 39345124086848130 38212120185476634 9259008593742 0))))))))
def a0 : List (Nat × Nat) := [(1379,347130055638493773664436265751875569680428),(1739,5172524540679445455259279123374139),(2157,76473450344594718382514321),(129,124830298675275239146258579),(2153,15769931033918618433507434478270376574684180461539663357788166),(1981,37781846741287222345310213),(2306,1148531168100114497),(742,19258972837732258857019),(1742,21559446364247221215256696302057740438962908045316),(1921,76473450344594168626700433),(932,1282544267858012916009362759691),(2009,1272640746879552511564451274781),(2025,7600959359116236038203),(1865,203550459267824317139163823819563546127623338223304712),(2063,7600959359112276566021),(2155,14246053782849267868440768390706833231343113529570539219461073621764628484)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20758919236886957 127867329075682390 63235575740834534 256213321283601222) (.w4 17804033189807882 133632127685201346 62004121586437842 20766065944495166)) (.seq (.w4 59470451732840578 285067650341733330 142923276897690630 129136238494554786) (.w4 280111486950646794 493936331005602 175996243020685498 314341082442829782))) (.seq (.seq (.w4 61996029822179942 98454907757436991 165440329974875990 77057453733910150) (.w4 216247039994433094 101121962116317702 109568015307576786 123357183903998686)) (.seq (.w4 260435450362665318 211653863611506 59329877483392578 138137794313651858) (.w4 137715899534610254 324474555173506898 142923276802005822 314341082446237182)))) (.seq (.seq (.seq (.w4 126741429266353706 237785893038655270 246927735286433427 68048033947917090) (.w4 109566060988140346 228770730794618398 212457114632914 294642481275280342)) (.seq (.w4 247635099263508454 126742808012983858 142782217295826538 125613347418345130) (.w4 129128610815746466 131804577131602954 239891410496068694 139826897437006438))) (.seq (.seq (.w4 199918982153736018 45534163236625738 211881484682470 285494711824220838) (.w4 200482019150464106 132086168225389650 138417126068915874 142644933025795978)) (.seq (.w4 239894606029721562 314341082446237182 324614957584031654 59216614645111398) (.seq (.w4 124625126921673161 46100244191186502 127586021514347818 124908461771266942) (.w4 131804577229245482 86490643997366886 128567576209852302 63685639818123550)))))) (.seq (.seq (.seq (.seq (.w4 109572851595149318 168394288373370334 125612385231638374 132232115346545746) (.w4 129693557749517994 140108381001420678 142644932950434822 314341082442829786)) (.seq (.w4 324614957584027154 59182005792348774 139830153048526643 138701070542638922) (.w4 177934829159124546 102108288599792170 244399683054274534 86485538127154658))) (.seq (.seq (.w4 162203836002928526 137856293500554038 245380086717550418 127588126122642942) (.w4 324614957747477374 138698231480910882 243553480065748010 76497912936107486)) (.seq (.w4 41873291997022098 263257389784436182 109565395440569822 295768608663994374) (.w4 21044263916345702 136874996619215418 142928821527055782 314341082446237182)))) (.seq (.seq (.seq (.w4 126741429266353706 237785893038655270 44263737590974099 61296968203044610) (.w4 243653648380006122 189823031145334914 122373580599660061 171812545487638058)) (.seq (.w4 240738292336759345 107315717262221534 74804004494444378 138136110485932106) (.w4 140108381002075982 243552015425804962 171771511196524767 189788426544292062))) (.seq (.seq (.w4 314344668743929410 129133966568394282 127441581765756218 275924394023164518) (.w4 294774684433975066 131523200995368018 127867329075548118 228742600053695206)) (.seq (.w4 64396396764267834 324477536052776534 228771620128195899 63683719971411462) (.seq (.w4 132232115476565490 127164109723471530 4292633115037686 245379700084246162) (.w4 127588126122643422 285067697749826430 129128610788085314 47119130876388362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236798823633848309 198376471408216474 63686064975578558 159674860421320262) (.w4 101123916333261218 143626994294135894 59185063916535938 13019353735562218)) (.seq (.w4 245383243518906194 127588126122643422 128427191037926270 324614957584031930) (.w4 127263311807063046 36805041505901098 35256774563406546 127723160019471902))) (.seq (.seq (.w4 189788267609654082 23719646473031158 198939421353647938 128567722261414486) (.w4 143771893754305770 63269921536804174 63411054198726590 24278558965827002)) (.seq (.w4 138698231440802298 137995072554470978 243556125761671054 142923276802005822) (.w4 247631504441806386 237785893038660258 163325874576327995 30475204604658486)))) (.seq (.seq (.seq (.w4 102671904142069318 196688098344372534 127160218506037134 123357183808576626) (.w4 286620555966349910 133915819839262274 137997215593860762 142785670514151310)) (.seq (.w4 109427153258876894 47080626278963978 24277760320147006 314341082442825858) (.w4 28640938974485094 168675020226887686 29344666236683286 16537378747915378))) (.seq (.seq (.w4 102672793205935526 68049215104816598 142781972375605074 109427153410657854) (.w4 17810724761701970 41028781107774130 314341082223680318 136448819892651154)) (.seq (.w4 256779565565808418 48063787413079722 288871483799445274 129130998556331998) (.seq (.w4 237785888846849034 16403719363661291 134900707375383250 28930103246389542) (.w4 122099364076785490 288871483831551202 324614957826248662 28964059133975142)))))) (.seq (.seq (.seq (.seq (.w4 145314263592667873 137715899536579442 41593658500029030 128431425771996494) (.w4 168395387801110362 137997310088122402 129134078230335374 140530297072067594)) (.seq (.w4 285071039054810706 94652083514150947 163608449298269206 237917228946102470) (.w4 124907654159076934 68054575223998310 137997322958605114 127588435356880782))) (.seq (.seq (.w4 122093686234356606 13018443260562858 37230015738218906 324614957816811058) (.w4 49755136817961738 128990196629438466 76077312133760314 47786107954629546)) (.seq (.w4 179795944661782086 128429248165645426 239891260245348174 324614957750881790) (.seq (.w4 112382308781890150 146865056070306730 127158960121778250 71504809366018) (.w4 126033760290145078 129136238494554890 47080626457879562 252840035711949414))))) (.seq (.seq (.seq (.w4 122796102398969706 127298684088946162 16258957482200414 260583248732818838) (.w4 257487079877186222 139823388352906734 124205109242040138 126037741727065094)) (.seq (.w4 228769554275569238 138706387702711094 128993340620344782 255199671611491642) (.w4 142638185599016170 52292843066855390 243124756430258182 127164268584702538))) (.seq (.seq (.w4 37232923463720022 25130049069974150 245385713021557094 126037741727059930) (.w4 129136238494554890 28958175117124618 39344668557385765 4578325748715166)) (.seq (.w4 212658886344722 47787942077498038 117276933023272518 102673046728935258) (.seq (.w4 126600790443756342 135742924697179670 127863854442286982 128992889648915174) (.w4 53411395137379082 198974945067211862 0 0))))))))
def a1 : List (Nat × Nat) := [(1696,3151000913280456828597458590062365927171422080920784584710),(2025,927851484266635323),(2063,702377037002554363964328713041126015598596),(1736,39216972504258761770688168668469231692),(435,31790492980833027753596274356477591415011481722908),(1348,72846082589947619112624275),(2103,345761116570924427260536061424262001614876),(2094,510091747900476692967463690302),(334,927851484267126849),(998,76473228988191424801562682),(1032,871579308492494928117959761949),(1277,479156789536303722976999844867211381973021),(1957,10425475487314469067540062586396717),(205,62267059069882404648222749),(2057,91581222492999208734531595),(1727,7139962838074702739612293600501792),(1413,212288267815631251744367678622976934447843992451006653429868396548)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198974880694865473 165444770971061509 137715899517832038 36489401349770750) (.w4 127721995862743846 196684078254983866 127158960049820154 124626252251467982)) (.seq (.w4 275917063582060046 128429029333206358 51722291898294310 211125560606730) (.w4 24418712314643130 124205109242040142 142782535114368006 12887386646842878))) (.seq (.seq (.w4 243549562968280630 285065219450408858 146723111682376738 49755136824250446) (.w4 4574851019905382 127867329075682390 127684837077361382 252277095509726098)) (.seq (.w4 137995746653181398 228772126880108430 25404394544339971 252310218417935251) (.w4 120404819051224081 121390007274373646 172338433971657926 252275828403543138)))) (.seq (.seq (.seq (.w4 243556125761670994 34695697164344126 285065219450408858 146723111580008626) (.w4 34980247371976738 142926708352287542 237785579504868002 250024027515355834)) (.seq (.w4 237785579504868002 250022787488062403 47080626294296130 145311648079747686) (.w4 244532499720537478 127722219201038826 101125887757192322 137995746653180410))) (.seq (.seq (.w4 126040322984972174 243549563228720690 47080626405445530 179621162212596326) (.w4 161922360879415418 146864055424975546 145315947245801546 239887240062371206)) (.seq (.w4 228769180603846194 28922612685669346 126596575906994790 299708901852122694) (.seq (.w4 131950142308027970 23863665097379486 128990265550504658 4575903276926266) (.w4 255236079046823474 129136547745964050 239891410662401034 252311365174206419)))))) (.seq (.seq (.seq (.seq (.w4 131523200812392245 286615775773527618 288871483776769906 140526775112368818) (.w4 34698772468141094 324474486350611426 142782535114365706 314341082442829790)) (.seq (.w4 128994607836237398 228734486860465466 245525385411632362 128426980546518102) (.w4 142926408002506574 127025176169224866 64813537067076414 237785893038654262))) (.seq (.seq (.w4 128001624006104603 126174600754298894 279582169613271694 125608824975330822) (.w4 63407931743867946 257479237140809330 255231401655865006 142644933025799402)) (.seq (.w4 126037741727059930 128565664975097370 109292566170240818 25123078458120970) (.seq (.w4 237785579504867686 112241576594018263 168396221078509322 125609430279586958) (.w4 257065563261178962 50881921396049114 24840173137756810 25122709103641270))))) (.seq (.seq (.seq (.w4 245380086715980134 314341082352521178 121815617173917226 107033993188675430) (.w4 165438938453052646 47080626377788450 139826571017260542 64813537067076414)) (.seq (.w4 237785893038654262 140532582087823319 66219992693018582 124344906099659358) (.w4 139826901695796762 243550069872463690 127017020027379622 129127528242155078))) (.seq (.seq (.w4 186656185455420426 199115618116503690 256634816585342093 31174485429394462) (.w4 122099673311022646 16405510321930962 102674073102257694 128566786068384566)) (.seq (.w4 28923523219523378 47080626494705238 237783307578707498 92679078680894495) (.seq (.w4 128001804604447887 165438938453056654 139826029817170790 128289653194166090) (.w4 127017020027379622 64813536900353614 237785893038654262 41737833142715191))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128426980483600030 127156821330821942 239891410569464638 101303063883746866) (.w4 131519253773885785 142922941899411102 41596622176361122 102956454321003754)) (.seq (.w4 76498115697117062 245385713123528534 324614957754682922 128285310983539286) (.w4 131520619654750118 137999397373806674 127860147885641546 131808446804599526))) (.seq (.seq (.w4 237779905957400542 23855646634448611 25404390371303306 4575169006865950) (.w4 131804671614327894 142785670514150978 314341082442829790 142820622958136918)) (.seq (.w4 122371248278274213 228769429694914730 245383758934114982 260477227349377746) (.w4 40076221764542445 247631504220429073 284895303129307810 260438749003318382)))) (.seq (.seq (.seq (.w4 4296288226976082 239888326714787150 302523019108254178 243831622044026022) (.w4 142786434834563194 128988998425315926 129135345141744954 247631512857814026)) (.seq (.w4 239894481635315678 87581224276793958 120126578301013186 91553363344530187) (.w4 128145368146974626 243550155670225798 127720325214178870 223989049455745930))) (.seq (.seq (.w4 24277914708541998 356007818497818 280841660160737294 6263013659050170) (.w4 152212384806797886 124205061997793234 25407005827736582 228776043787914782)) (.seq (.w4 179651406038859963 6509709176283458 109289267730386302 255237066716416802) (.seq (.w4 127157095986430510 124348892035878738 127861986121943922 76500506857282150) (.w4 126884554531967851 128571016503038826 132231663187761766 42436186235147022)))))) (.seq (.seq (.seq (.seq (.w4 127860792063501066 273385476795471838 138419526917885134 124345803781246802) (.w4 239892385516945890 66501268959238758 109849133886414558 123923788886118226)) (.seq (.w4 234124012511076351 267332875689200258 139967639373290018 123923591410555494) (.w4 122941662025058902 139126207868903422 216531680437666798 128708236320902178))) (.seq (.seq (.w4 279152982259598350 22730193178265070 130120949822455986 256072004064710250) (.w4 318139070265757234 124205044712934998 126737902996759558 127156838359305666)) (.seq (.w4 128571016503038826 134058269846903398 6581326727025530 172474906540842049) (.seq (.w4 6123216903150378 6263344386475502 16962657661550594 127973029221827298) (.w4 76352976018020738 135889228588852134 20062559008263954 25968044553076850))))) (.seq (.seq (.seq (.w4 228772728250371454 100282068460313002 138560268630167038 124345803768144902) (.w4 16961708583095826 128571016547208734 318108461222140518 309524123075288666)) (.seq (.w4 246508692393233714 235950301209238190 26531020196746010 25688541047230026) (.w4 103094004943618530 123926679431482910 25727032462871126 58617926292145805))) (.seq (.seq (.w4 54255244560243670 128708373852786254 127019253407747546 225820187134332326) (.w4 179936441650975102 201046747148263134 66078271650729238 74663520560678758)) (.seq (.w4 232153923885533274 100138625161824314 125194210114209922 138137626626163418) (.seq (.w4 137997310086811470 127440941887330978 36909191340300902 37229680828292434) (.w4 175429281398456966 221876591142571598 146583525318400094 17278647088384286))))))))
def a2 : List (Nat × Nat) := [(1252,45196733611083122778871338910961770510),(1414,42041886243828790019764731465839018008),(1827,1257824460501575722926077337781),(2134,62265103399723981695352849),(284,284778813808651),(1704,113263120638017),(139,2596462895356131038965345453981701),(1242,76472195965997156377190545),(2047,2821372339032828418558150726507409321953149075),(46,384643665659012264015193594575315692463654330228359174),(1738,470617953541265115031764556885237972035534523704084933740456198322560617886613510),(1676,4543767367087272032109275538153537),(182,626459624706197558879339421724),(122,3434338052212865875493797017961124925772646725697473844787361220807915386651871938336226522998965752948776692139766779955743615092410847114800758790)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 66219511580530257 74811099780810582 74102120947320906 138419526846585378) (.w4 140108432541290314 145174518439284170 25406877005844326 121530006075936286)) (.seq (.w4 34132635746111346 100142159913746998 76638883277248966 237776770527333926) (.w4 33425993181200875 37225072328377370 250723837675242118 115197574901863290))) (.seq (.seq (.w4 146587218880826894 304350954005663218 137715839352769542 324474069842202450) (.w4 123219401457602002 128289202123768778 63544110963202662 31321742938538674)) (.seq (.w4 221876591144666630 102108288520362254 324474542183876438 104362184230765266) (.w4 124348659935022462 100142159913746998 76638883277248966 187498359822683710)))) (.seq (.seq (.seq (.w4 241582888842364686 27517892211181666 138415846018059830 122240410812485458) (.w4 127157095994560062 243693942653784938 239890195181407006 17282783161550978)) (.seq (.w4 125611573571292161 82405108987791646 106330413066946390 127017556919782998) (.w4 139967643513192938 139122192074083758 228769395175266762 103097294862097166))) (.seq (.seq (.w4 128286109800143522 151891461736170202 106610676882017398 236653761224314950) (.w4 232153923794046538 124204018263198494 25406877005843314 239890938157403678)) (.seq (.w4 59047671036746342 70392529493886 151789321858384950 237779862895660374) (.seq (.w4 25410437535835142 175011432874675543 37226205983866886 186555355530172999) (.w4 175011432728957342 237780197814371866 123222991942788102 2190584744215250)))))) (.seq (.seq (.seq (.seq (.w4 167837244025406954 71062431145110 299004016159032078 137855640657268210) (.w4 124492210718838610 25406911380920994 299038959870870474 216808349363017197)) (.seq (.w4 146581450741320438 66360751760543798 34129448775917874 100278795696937318) (.w4 139826918909742590 140108441131487058 126737902996753866 123219586031618930))) (.seq (.seq (.w4 239892385516946130 224832176102546022 6967676105331470 50172938221191182) (.w4 134058219639473546 42434356357172954 255236663029440939 166567196207025934)) (.seq (.w4 24278395992216430 315605112829444098 16962533221271370 123216446312746566) (.w4 127160115448587270 128289541526328170 128810771343934170 115198391059809526)))) (.seq (.seq (.seq (.w4 119281431660797722 127297060659336434 279162061721896798 264518439444751114) (.w4 128706758896455126 265223170793480982 128567567623067670 269310892830689206)) (.seq (.w4 127157104679656926 137997314366706538 124345803875618258 295584695045000742) (.w4 302378614912392366 47643786725492094 38633782991720430 303218921103496434))) (.seq (.seq (.w4 65663669821447934 16118263011544914 53552240204227355 129836704597737478) (.w4 135604716934729318 47639968386684719 31035470307300595 125471368569099266)) (.seq (.w4 156996076490001790 6685634209320042 37656566002288470 200207617968901618) (.seq (.w4 282390219398909606 142078834679812074 324474550876573646 121809080121887602) (.w4 216531607405792034 124345782296055370 168956903116702118 237783307464016970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 213719516318572947 128285061845290190 140108398183255902 109286527461169766) (.w4 258330086515248454 255231521795807466 212276773457586 135886183449035814)) (.seq (.w4 124486515652366318 34129624876518930 127441723655002470 124345782400784998) (.w4 302410857073673334 128149336523607605 310680026527632646 126598522668911726))) (.seq (.seq (.w4 37367184281764894 49048515793060394 153902815361433606 3874659771945818) (.w4 137996820464082094 16118310150410122 109285719991192646 124351219725831494)) (.seq (.w4 34138743196683730 43981644116990310 237777986003600650 174305279857038015) (.w4 30614313412432974 89303608063757870 96619698222729434 37650561699087390)))) (.seq (.seq (.seq (.w4 125608223520530890 131946671961079998 143346520189371762 137997310086287310) (.w4 140108441131749210 16118675242159562 127588181958003490 239896951064694222)) (.seq (.w4 65517232919216550 224412351724362342 255231581925348594 168821208106471406) (.w4 103094077966721426 119559831502913994 125195704959828938 128711041121193522))) (.seq (.seq (.w4 124483092400644890 239894305367598086 14849031350456146 281378652441346098) (.w4 134052893838221986 14857032893140990 318146732513100234 216531607423094246)) (.seq (.w4 25688485307158090 237779875971403218 302413472835639970 143204477007367857) (.seq (.w4 136589905233875647 2182051712796138 136762696078269526 93523958723841589) (.w4 74664650091861154 122943062188989030 304348651933996946 218457130601478)))))) (.seq (.seq (.seq (.seq (.w4 49050723560522154 136730844522418542 257487131277991086 6263511903700462) (.w4 315886334424711170 109289267626449254 121817944935435042 124205104947072846)) (.seq (.w4 126737902983521286 25688485027711858 127441616375450694 302416934569843362) (.w4 111961183911480061 119563611125518386 124489564917402658 147811178252536690))) (.seq (.seq (.w4 147883182304203970 153619008077110197 247914474035289226 4855896499097062) (.w4 22870977876657378 50314792401044546 16122338749251602 135890834858087323)) (.seq (.w4 221458226983928110 176556633249091242 38633782787244306 272819623324877746) (.seq (.w4 65661934649803826 228772702216062446 265370230397931042 302378374327895946) (.w4 125186487962111510 239891479276364806 127582400930844110 302416934569837274))))) (.seq (.seq (.seq (.w4 210585818934092601 135882111703783658 257061401437867698 258330641566994254) (.w4 221459054975881042 95078001539911630 190495519970894787 144612186778439390)) (.seq (.w4 143490736461516566 138000990941813898 126741429151671302 124348552685355462) (.w4 38632494278056550 37225067876517562 37365809636508298 135073957648335122))) (.seq (.seq (.w4 119701097469381929 95491766784035730 14144540808650994 280141683622743610) (.w4 153903841785224226 149259487592652154 132086168113582862 129693557747814002)) (.seq (.w4 45106659348909662 45388537970753726 492600574018786 37796341417574406) (.seq (.w4 139964568223024174 127863875904807942 145173775403653478 240876091837976014) (.w4 239890938276154950 237779871398170154 88738570639675135 5582465997098))))))))
def a3 : List (Nat × Nat) := [(1681,53337423459428145558269090420853415978),(2124,49876375140915263761234052748459234153638207545361),(2154,279803768539697378868611907601),(182,76472122156502862730371100),(2246,24426856575016986282409486639096389649),(1483,2631656732091887543450468580012901563793285125),(1340,5801160365016600633732725779578891),(2244,42374274412023585732210344626375254074),(1534,1918032885738359940718990118342329358996324357),(1199,53839818978047858808708194232181301252),(971,149755981207199186734358813072678810468488705369345124211573702660),(379,42374274327843058413314637994591920240),(1050,1341998337326209231377505869969),(1254,8638260620863732678842995394667897819583880615950019822084112),(2148,5131957245591694383545393764220956),(1711,76472860057816297943228561),(2064,135770498646664118854285813234108156841265711543009690795234082820),(1502,10425851808693151072974730095083527),(2288,5172640914600769589235794559787066),(959,3579614004185013254228911430990997155293282332),(1299,334878394358198233748012889214857174482998)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95493239959917645 128849081276239006 123779559487901270 36663247500674882) (.w4 138560277219839742 15977607208308170 302378417408380446 25688485236117030)) (.seq (.w4 88563186863902242 78890506983638870 128145415309036158 172196094456038270) (.w4 237780215100408846 210020773266656714 66500488426099342 126600532719241778))) (.seq (.seq (.w4 129128619263857370 322081450935390066 34554968373139882 137856490980705226) (.w4 138700593974939474 100144419066547762 127156808323633182 127447023562726078)) (.seq (.w4 127297842167749282 118856383528409702 93105010599987754 275076774786698766) (.w4 103094077954270214 124346001313964870 120408242284072478 275110477497044550)))) (.seq (.seq (.seq (.w4 5700046640323757 129830399817454367 43559564919509790 234159252726939838) (.w4 172196279112113237 143206846686532402 129830399584705622 66220405090717843)) (.seq (.w4 128282248845004334 137860253383852206 228772655055441746 239890976751815714) (.w4 237779867094159726 135883670892092123 132086168098508738 149259487422910062))) (.seq (.seq (.w4 38633138521441778 43137360883417094 324474490788971718 109286544624913938) (.w4 492871239404894 228772667839420926 124348827428915998 141903128744234450)) (.seq (.w4 132086168137699970 21855867845676654 35818642150988862 53273179015418526) (.seq (.w4 315889439530749526 324474486451016842 128707768261611026 15980849606885646) (.w4 100139153519483238 127164204257447374 237783307467823806 143206846810394450)))))) (.seq (.seq (.seq (.seq (.w4 315885320649742203 66220404919702690 255231607812596426 43001674517124986) (.w4 22871012286203102 211129890832878 6263013659312130 234116826920325266)) (.seq (.w4 128707768255188026 137997314371423998 127863875904807942 145173775403653478) (.w4 240876091837976014 239890938276154950 135080060820196906 34136737253229597))) (.seq (.seq (.w4 66077399970030414 120404282311376910 139967639209712126 228772586522349002) (.w4 124346001313964870 128571046567543238 9542221303323298 124067279420859213)) (.seq (.w4 324474069952824338 318038860178725318 144752645139795633 258329305776099338) (.seq (.w4 249285832357384018 279860891618448774 193906205053624334 204140682607140637) (.w4 143063803915869854 129412151492679046 71921411231890 6686407288885614))))) (.seq (.seq (.seq (.w4 774754153858662 37928759554670610 37226206018864178 139119297210426190) (.w4 232153576005635454 135041341738128570 228776138276536774 302378417277313862)) (.seq (.w4 239891479276364806 127440941887327694 237779888578039338 53417227963638163) (.w4 228769579767369246 127869236154409798 127441590532771870 135750543053789798))) (.seq (.seq (.w4 37234431066570754 124208089881186990 174312614867337930 236650088817168146) (.w4 31455960405967910 129131956373753390 111957713534788114 127300981731692094)) (.seq (.w4 240876723398577558 127158393346268534 126737907464736202 25124976806923122) (.seq (.w4 237779914525579622 265399513398188706 66501111199764701 128285061932715282) (.w4 211037889061527858 124205040505392182 123218817236668262 228769554075028258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 239894305368774666 299035695792983890 288163759203228457 239890848102419954) (.w4 109286527441768294 121815277664276042 288202448246345302 20059810112668349)) (.seq (.w4 274228922590889754 306745840695578126 69597207172814258 107032885032978994) (.w4 139127801315792722 128285061972036990 139967634925096782 123219903880564622))) (.seq (.seq (.w4 124490458264177442 216531607327408582 124345782400781898 47923092621304838) (.w4 128571794051894870 283770756137160234 74511366686218 189504164309703766)) (.seq (.w4 288161048955657402 299000734703748434 124490458265488966 216531607327408582) (.w4 124345782400781898 127586631358817286 43000883207314022 237780197797594314)))) (.seq (.seq (.seq (.w4 185427285837319558 306773281362084410 131945739825913689 288160009836896782) (.w4 267049511134236134 228769554220384710 137997035173386250 124348891849630726)) (.seq (.w4 282361195115253290 306741382534860774 48456979822354842 125045591264265582) (.w4 190075274540810946 128282828614734314 143205185550752170 6266535658590162))) (.seq (.seq (.w4 228776885482488866 316170691136136006 267049510971576350 127585141025079750) (.w4 324477600290904678 237073950822015443 196264476086998626 66078379032256970)) (.seq (.w4 116886076928362338 129129826100776142 93104903254511486 224412352720606502) (.seq (.w4 143486016303861778 1901809407690530 211125560607866 201607197268968134) (.w4 151226470779129566 304634082486976574 265360536462623806 128566751777724774)))))) (.seq (.seq (.seq (.seq (.w4 15981854923227254 139967634923261318 239891479276364806 127581679375683022) (.w4 216525405485996646 272819623487245171 34129448861893666 128570677201405770)) (.seq (.w4 240881907424103830 127159385251455802 302381101562399602 145174518439281370) (.w4 237779875785022114 208361853904650971 123083448573559842 131949943673422550))) (.seq (.seq (.w4 43984225627742434 47639972710357003 148838481866196646 142221590686273518) (.w4 175012150109345802 24278395750778122 237780257958724190 83955212871503278)) (.seq (.w4 304347492287186782 230178548121016762 138560264334936466 230218328109813642) (.seq (.w4 226662464599169057 79448994466695194 74804004494968666 77202503219480666) (.w4 220328422938185274 230180059917255554 124061159104908854 71504797172750))))) (.seq (.seq (.seq (.w4 138143072771047550 138278793652801374 124492210613063522 67909632958468126) (.w4 25688528022998566 37194424323349094 208362970596181774 124207815177077734)) (.seq (.w4 208329814299051834 144048910301339454 308005301221789702 100419992661074950) (.w4 65094981975608862 25551110507662930 37225067864719782 37647293220586710))) (.seq (.seq (.w4 200200900686155911 129412516566602810 51868608644453034 24278395848429334) (.w4 70375200457022 124201952347227174 124348891849630726 128987894618852782)) (.seq (.w4 200235041315554010 144048910408555437 135887128382739114 24280977206611730) (.seq (.w4 114355842024178762 89159426024739134 66641221592353218 75085745767253858) (.w4 128849081228926226 31455793072770594 8763 0))))))))
def a4 : List (Nat × Nat) := [(1223,5517216548290264019891539864068108),(1663,48049185804864040746056387265812181674618966499345),(1299,5517216548290264019898686756872209),(1502,1272686987480284344010697457671),(1261,931028837256906226741799354372),(1060,384654811794497164860217874657464252020587605667135492),(2179,5731397696085159070491399738776773039245803524),(1885,699644972536053496868408512554477478330372),(1432,27587103519240452436000814775316974416915847012358),(182,9334975849181672382492),(2148,200106803229098424983690351298436003004447),(1538,85404643209547167958610913058800001038),(31,46952379374184650342492769495000254961573295292447),(1635,343039023789056395689922915013739144159276),(732,28581383733106592916718197603416932383),(1057,3579548669138945063085324151768733781758017552),(1422,279064774780048868839856353139717728075792),(1771,699644973124282993687210297557613545775132),(2190,1467967913228240202848059027515991220986409451840936705389528536692544891102334553594500288331078006208725020)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123785645714640429 137715856584672270 124205061997662034 25691912531813382) (.w4 123082190032668554 148829896315413051 34836434927813666 103096319926797266)) (.seq (.w4 124492210558010070 127157104680704674 120650359251340842 121108004113422186) (.w4 66220340569377902 86490232566257110 128289202224434218 124061146137428958))) (.seq (.seq (.w4 140108398181551966 239890113489997258 128989831591038538 210898808347662950) (.w4 111960367909640518 196682660860987670 137997331647760718 138700585213300578)) (.seq (.w4 128565686553348902 128707072460394066 113372526322227814 173742991384447418) (.w4 237779892963707054 220751223863807127 67345063679429742 182644714864054302)))) (.seq (.seq (.seq (.w4 83811573236959541 123079166427072346 280108755210538026 171920542385505610) (.w4 43981794450277566 37788017771347986 227680062538843182 61438074924893669)) (.seq (.w4 72411467199057707 77202155319396338 237780206510345762 128003591180554375) (.w4 109566774080635766 239890113384746854 123785877474445194 249317227486157743))) (.seq (.seq (.w4 36669625501158958 128565686516390214 127581679377520990 124345370162695626) (.w4 239890113384746578 237779875787638666 124909509796334451 201049581758778850)) (.seq (.w4 66219004828000714 137856585420834790 139967643513065310 317330186248326546) (.seq (.w4 285877592132623497 175434895044841494 127723838644232022 22870445596152934) (.w4 43982013505799910 211121269441202 37226206018863106 228769858939329558)))))) (.seq (.seq (.seq (.seq (.w4 123219470255853002 214839716666871186 127160209950313330 25688528090897058) (.w4 150523899066161766 236794751955965038 38634375494181690 70375191151282)) (.seq (.w4 324477789188195366 122234268973993426 129128610584790958 127442002722232282) (.w4 128990119516507678 25270099584942810 125046914368839615 37231201217216514))) (.seq (.seq (.w4 109151330406963582 128003024313585138 124061159127587362 324474482052243390) (.w4 69176205768986066 214839716666869886 127160209950313330 25688528090897058)) (.seq (.w4 317266209660410470 37365805306021606 74806706082874402 76495040497911642) (.seq (.w4 249320387590852446 124069779023270454 71285558703755574 252984360663716234) (.w4 214838110409393958 138419526846581618 239896951064432466 127157104680701478))))) (.seq (.seq (.seq (.w4 154320860469631590 16822014718581582 73116250001837638 71426296184244302) (.w4 237780206510344170 323772966862032278 37373025146044982 126875917644665698)) (.seq (.w4 72412669836987754 106329158991813454 123360108941215770 66220916135893350) (.w4 230037462740830038 102815708348881870 127299353946949710 16114925847907910))) (.seq (.seq (.w4 183737805541019714 138278789358226270 124492210613063562 100416981893189070) (.w4 127441676271950498 102424853328108134 124767715502265149 109147447886027110)) (.seq (.w4 66220916302220238 228494714818070358 127299336767212394 16114925847907910) (.seq (.w4 137997314452950570 124492210613063562 25688528081066658 120788433752496742) (.w4 146440588765236050 66226310610619342 102815708184905574 128565987047704654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 25688381948501374 127439868250884902 15833738500574638 127159466887941678) (.w4 57217474034113126 128001873104012334 114774915886947110 324474069840891734)) (.seq (.w4 114810465375424046 37647851513643569 244538797017858550 114774829994675694) (.w4 145180621401294866 237779884282682018 500266047213054 36947497001091558))) (.seq (.seq (.w4 72697546427795970 124205053407596042 237779884282684422 120685803365305854) (.w4 108723414281557838 189931212804918322 304347045793957854 305474418671421926)) (.seq (.w4 79449608668517542 66078271631591614 74807685281810278 137854661279156298) (.w4 139967643513065310 100420430767001034 35117901051006382 127580644290664806)))) (.seq (.seq (.seq (.w4 108058527678008862 224271993196716381 71509336981510 124208089968083994) (.w4 197672177347562926 161219170740568714 38775121661991098 59467621111890614)) (.seq (.w4 128006692160864822 16822014803641202 199220879172767302 228769859163327486) (.w4 124492210626301782 25688528078183074 25266113752532874 102390420476071510))) (.seq (.seq (.w4 265684450108443506 239749002316814369 87893282407650746 66641221591697618) (.w4 75085745767253858 93242470952669298 128004523091231590 250869896639745614)) (.seq (.w4 138278793652801366 123225573217865570 237779884282678678 88175526317951999) (.seq (.w4 89159425995905694 66219391379376578 75226470362974054 128849081400887382) (.w4 31596500409716278 138137622252815218 138278793652801374 127723005275213666)))))) (.seq (.seq (.seq (.seq (.w4 16119266747062886 235531589255106118 124345370162695198 239890113384746578) (.w4 15836908095999382 102394629537599022 127158393165515634 305158885817388582)) (.seq (.w4 237779927511012562 37365809635459074 242561574548709859 92823557004792206) (.w4 239890345573289534 67906622083108302 127719753980251686 237779867175291742))) (.seq (.seq (.w4 63547890656058750 128145299242425966 127580644372059730 16114955715808666) (.w4 92116609693976890 66641217449298262 125611539180488546 128003037094283338)) (.seq (.w4 34837049040244286 8941656021861330 15836908319870378 137997310086811470) (.seq (.w4 239890848102420322 127158393074683474 103093944809098790 237779111283983054) (.w4 128570668611832671 127445116538259258 103132650963537490 220432880311425))))) (.seq (.seq (.seq (.w4 37226206237884418 35114950547411810 206534203619578719 92538813511705398) (.w4 129131969297194714 218217291890368094 87899849377387798 78745676519640218)) (.seq (.w4 66641217436454446 123359017815967586 75226466180337142 242568240338110550) (.w4 102815708335507610 139967643513200102 124345803954392974 67908902614535762))) (.seq (.seq (.w4 102390424820846118 239894305367329650 280137994235058527 134335339272281674) (.w4 35123626243202810 128256660433213798 249601773294525158 141935210973303666)) (.seq (.w4 239890848061132466 85501870437892554 141976197844766238 127299972578479673) (.seq (.w4 128847526491919266 322223897756501978 125049122008275318 134622973391345858) (.w4 141977580837342890 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1422,41875225634591935792627387340402729021),(860,23021148750488731780120100824001112491864936546369),(805,2810215159456286709052496530527071015009353780),(1297,90392392286657900501910579528128888944),(1389,2687521584288274965031864119789711421500129392),(1617,29323874565549175963778279422324923201688627830800),(970,34714722965278917559388849807286059559398438043692),(1057,4219236429192232637208092013109272),(1771,40047151762217647255176145326922211356),(1063,49852053861079178253467951991208910889),(1404,705086334443720335748370257365054968422445),(767,29232263056641226308291054638127907861439868952609),(2168,6511282416763858079285322642366523),(727,507615867821905898327570087952),(732,61964827614988097498390556),(1239,8638076720653097773618928066004250551669904634396037662220329),(1623,68009641419193855934431248),(2240,28581383740537861221305531185869864991),(1008,977543809469276530947243113989408178003551200436676668600143694859739836916012601313458443650751186797906834558093926317650794573577684659937157290457445369802659316621328)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9642319936819137 62136771540616598 38633782778076726 633342333747338) (.w4 37928755259441166 37226206018864178 67908902706283538 16117816231659442)) (.seq (.w4 214839669655931262 239890938122937170 128992881076801362 127869910333719258) (.w4 237779867175291742 128848084889276355 58765299745099322 201887937901035786))) (.seq (.seq (.w4 56229873167697294 110553169064429110 237779910043966114 133915802661752562) (.w4 93245609432813290 8518395498270262 55948045736673542 70728230905908770)) (.seq (.w4 67908902804202438 85501780139771826 318143648813622018 138000428222844750) (.w4 25688528175173190 102390425058479566 26392176867871602 134619438660128706)))) (.seq (.seq (.seq (.w4 55982362650152682 130957244605210473 255227759570649498 33285964613226474) (.w4 134619438452507394 123783162965460750 1478029278250006 492591947255358)) (.seq (.w4 50174441506413286 270294676592592262 315324951867755978 127723151487602218) (.w4 134197294816107110 160231346492051175 43980475848525198 134197011277350122))) (.seq (.seq (.w4 124345601913851558 67908902614535762 318143648813613514 137855516002946610) (.w4 138000428222582310 26395535626669638 93245609505689538 36806630657691190)) (.seq (.w4 44265824885998634 47646638718393294 324474069846003170 16116557781598938) (.seq (.w4 127869717144473130 127442002722229086 128567907051441694 55982092163684702) (.w4 31177260030302605 237779875892628926 14397433791709914 129410004118343434)))))) (.seq (.seq (.seq (.seq (.w4 283103158133655102 38352501288541514 14847953238820582 37788017771085842) (.w4 36808503269065766 121389968718764434 124486098824797134 16116557751323430)) (.seq (.w4 134194902475935146 315326674159210030 127869717144473130 239890938122931038) (.w4 103097183219421010 237776770527989278 165124354840137166 261003515534052646))) (.seq (.seq (.w4 108440835454607818 66219021999738930 71285726204074358 141934562431667942) (.w4 100420628330647370 127588156171290546 102390425052583898 138000428222844750)) (.seq (.w4 127159467005382214 124348827333103186 224131027006759942 34414230854109454) (.w4 138424942751322050 124345803954392930 128565810907909714 228497021318532650)))) (.seq (.seq (.seq (.w4 137855516002946610 138000428222582310 77198396219300454 124208090042934006) (.w4 95493084384437254 238483584659299078 127723048338397542 200201703787136022)) (.seq (.w4 16118774011074886 128573404586249770 102390424820848990 127159385251449714) (.w4 138560277219708750 239890848102419914 128989797286350694 192003192105665242))) (.seq (.seq (.w4 107033452037998866 88737698741552990 128143890565630418 140108398181814098) (.w4 113332009750174310 103096796671838810 228772685067914282 151793007134838194)) (.seq (.w4 25688824450327558 128567056487751134 127447504681373226 237783307476471634) (.seq (.w4 124773312082512735 73819636785811006 124489564926316374 124911502408882850) (.w4 122938742571829299 126598471150014014 73823192933799530 173186119008587754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110130883665661406 50320908554017442 73858978507984370 122939915012344161) (.w4 254383197054242178 121531612391609086 228769579811801846 304350524664384530)) (.seq (.w4 99012132398762250 66078808535534006 111825415700286138 119840593516366978) (.w4 127300990378909422 30752083979472438 124486584220582754 121809080123198926))) (.seq (.seq (.w4 67914048076188450 318143713238125626 239891255950642726 1760444852797458) (.w4 71917120848970 22870372344071202 1478883941745730 102387671682711742)) (.seq (.w4 1520184466935230 323775313026031681 179660794988796134 38632494278056550) (.w4 38351663543681026 492785254989830 307764684154537006 59884134298486021)))) (.seq (.seq (.seq (.w4 281413818568213790 3870442240942754 25971648198155438 121812567645034854) (.w4 37225067859739766 307758851565224126 79167541079772749 189647663303164802)) (.seq (.w4 307725131878566770 123781745598598714 324474507927293770 124345803787406802) (.w4 123218731243212370 128567056487751134 318143713238126102 239891255950642726))) (.seq (.seq (.w4 279824437106380362 126603247216960190 304350524587183602 26249558164966406) (.w4 139967639208793358 128989702810439710 110130145023689434 71917181929858)) (.seq (.w4 37365809658659874 36804002109129266 124202906018717150 53133265132299270) (.seq (.w4 126599746818613054 304350524587183602 139967639189392390 62139357173586534) (.w4 276624087265543666 125475977166656690 278593257785200206 66078804245025610)))))) (.seq (.seq (.seq (.seq (.w4 242283501367792526 58055088008136334 123077547117841450 307722520436604950) (.w4 36803989258568758 124492210613062494 100276244404833742 110129157210312110)) (.seq (.w4 216950731805756998 137856581178172242 102428963617708706 34420157908979261) (.w4 128989797466835806 102428963617702618 34839510058470965 127441590532768742))) (.seq (.seq (.w4 322542395309493842 81563823569573689 307759783687293518 111823165137297865) (.w4 128291534445284690 127298009586934314 237501600562350230 137854983395150890)) (.seq (.w4 124351473124708234 269022769179332178 102818577224374946 237779914442607454) (.seq (.w4 234118557818329547 232294206023998398 125194214407742414 124345370162695006) (.w4 128707493378592294 67913159153752678 77338357463419743 89269842035412822))))) (.seq (.seq (.seq (.w4 278592557691243194 128145380919281858 232291109357028222 128708661625032126) (.w4 239894305368640402 111819561881608747 137855713627937358 236969806298288010)) (.seq (.w4 234117943603430445 307729749079425762 128567627905960810 65232910392430166) (.w4 269022833698211622 124345370162695626 121809080123199014 237779914417309578))) (.seq (.seq (.w4 256081722476567202 234121414055370194 37647293173662934 324474069840364574) (.w4 100279177863171538 102390424779954850 102818577277716362 64391341674925606)) (.seq (.w4 234159252622347858 112247435025388945 90286055945734882 232289245374515030) (.seq (.w4 127300303164476362 137856104333642690 124205104946810758 128707493328391558) (.w4 98061982601775966 0 0 0))))))))
def a6 : List (Nat × Nat) := [(1694,239471430011893179455416632505067529720668562179489823),(482,7564065870964857208848),(732,2843673084563564628595780870274179219443572790),(2291,596753597419697968070844194844),(1650,42540346742248737934941407734884622432),(2186,2854842514802619724581282684277726310994288697),(727,61964827741089985435541532),(1663,306288195753082519680154339343848622522396),(696,1569461778322252672580907828418754138844050376732843450396)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128849046888582693 64391341652117302 239894305272827474 99859237496064739) (.w4 209771251542067130 108723968344004434 137715856584413014 100279693273927506)) (.seq (.w4 69633228977802090 121673913176364541 185845878624815582 128145380936193902) (.w4 232291109357028222 228771778984349118 100279259467419470 127019403733172946))) (.seq (.seq (.w4 109989527633464910 128987873145456570 121812224014484186 239894305367590794) (.w4 216524920212327139 127719272830533658 37089999720612914 127297184947967486)) (.seq (.w4 122373606328307254 98031097552116318 129129826091730874 124205040512337702) (.w4 128989702797206534 239890109179298522 67908962839233234 128708322289591246)))) (.seq (.seq (.seq (.w4 218919036881050214 62137042197352222 70375459463394 4152874780132390) (.w4 16009664657686982 209771874370916573 106613107857363014 138419535449495022)) (.seq (.w4 139967652103262086 102812555710369678 112205611689117826 152069504114560122) (.w4 152105225374862114 301811546051780745 79871214445757474 128005558237466170))) (.seq (.seq (.w4 159248365872153454 121951681740866586 190211888917320642 113795547297549270) (.w4 87471804382513642 66219936827770722 111960110212123766 145174982122606414)) (.seq (.w4 121673350659640098 146162283418946898 138277767157585390 138138120589217674) (.seq (.w4 120545590890270558 69595175589318882 128989728546825166 324474078417584858) (.w4 121811420879323858 124208154364020618 88140308678905418 114069944230547742)))))) (.seq (.seq (.seq (.seq (.w4 139826910259644898 114107194453069658 59462334064956913 197388070601822698) (.w4 324474507927292362 82087832175447610 205973229275120182 137854652727367586)) (.seq (.w4 127442071476047698 82690256099544626 113932170193835939 66504959447599578) (.w4 128004630576434346 16681290168206190 36669771530178990 228771847614959646))) (.seq (.seq (.w4 139545693026063634 139828722803742538 137997378806156182 76635786638462862) (.w4 120545590930640470 69595175589318882 128989728546825166 324474078417584858)) (.seq (.w4 121811420879323858 124208154364020618 113261949276589642 74511258951549) (.seq (.w4 129130100901874082 152073257928428926 104362875715391546 127580871980554598) (.w4 102818577225941446 139826918910004710 140108441131487058 239890848102419914))))) (.seq (.seq (.seq (.w4 25688528081063374 127860783532281222 69631944906967902 75089160258524417) (.w4 301959262799206262 286198627077656334 299566120081758438 305189245646212670)) (.seq (.w4 322501073439884326 324474069842333522 128708322309642914 16961992054604498) (.w4 69598611505088394 237779927232745042 224270176571662727 220248128298094))) (.seq (.seq (.w4 36663251770212354 25406907178225490 304173886446961122 175012150100168978) (.w4 24278395756679994 37788017771479646 66501269132117026 140108381077577438)) (.seq (.w4 189259372533815391 76357777647933985 137997310086810242 72095109632560986) (.seq (.w4 164459071764630706 78463814859557354 66079199340464150 138138137924013042) (.w4 138278793652801358 145174995008819042 237779871493459814 50881500711259123))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63691468044437222 3588911423328723 316739001115548758 126598269408057530) (.w4 125611560655329374 127588065918651378 128849081275582586 127720235107812222)) (.seq (.w4 211318453424821506 35115066468538726 139264733447652306 301956093179662186) (.w4 124492210613063254 124345803875618846 25407044509175334 67906355770363442))) (.seq (.seq (.w4 128988032058722110 210024733145760474 219482915663972190 137997331561125762) (.w4 237779901574221666 189646293405829243 304346835136875662 139265519382235414)) (.seq (.w4 128289202235051882 34411387529667534 145174990711885254 25688528081063782) (.w4 128713648055716642 323741250804062822 123928904256264422 37365809718958694)))) (.seq (.seq (.seq (.w4 281412422796612867 189680627138236830 158966942610691625 143063748046166246) (.w4 237780197920674670 33284757480734726 25404235521785858 53133264841313738)) (.seq (.w4 285738074398727998 208932590624640998 228772131130252398 11189238081454674) (.w4 62137235520163390 37365805306020530 126884687704032290 128564213216911750))) (.seq (.seq (.w4 102390424779950010 324474069840367178 128989702904679890 102423779693757146) (.w4 128564183314927145 68191649122550966 19914988323019862 124348891849630726)) (.seq (.w4 65094934620999206 128986958292517618 256075620527833818 61398811408926602) (.seq (.w4 775501500717134 257057729024819218 15977598539733350 158263396894314054) (.w4 54258242456982382 300552716907777822 239890848102417074 65094805777223118)))))) (.seq (.seq (.seq (.seq (.w4 128986958292517618 256075620527833818 228735685063411594 129132983013803478) (.w4 59463416434462250 151790752167559622 71504798615266 324474490857129874)) (.seq (.w4 127441590532771282 102387332440460678 25688527994423178 299948854157449830) (.w4 19922019112648858 26531003190412758 132226841128010706 74664864955797719))) (.seq (.seq (.w4 127580872027871782 128564183187131166 124492210627743566 67909727340141218) (.w4 25688528057730874 171601371493505638 235524704345727974 324472360562921686)) (.seq (.w4 102387332440460798 25688527994423178 323349616198785638 65094934523348150) (.seq (.w4 121676476410200818 228771972111206498 128564183310732842 324474499337495526) (.w4 65094977573031378 26536272926150226 54117711178303370 210052726518123358))))) (.seq (.seq (.seq (.w4 138704115674320370 774817741115218 292249209431200834 324474490682148514) (.w4 102387332440460750 25688527994423178 48488949253511782 302233874364567522)) (.seq (.w4 223006339473017746 42439033838308934 224271563860018854 352893959081426) (.w4 65100402119083050 50737348477128142 212547228729346 37647293220586534))) (.seq (.seq (.w4 68191215336495294 102388595124935330 324477535774379602 59884134185605199) (.w4 306316726362902682 179655159874003518 129271418350146318 47217631407315022)) (.seq (.w4 38633988947116682 492729405473714 37366952062156806 127868218208355362) (.seq (.w4 324474061153961874 126034215649218002 237776770527987514 68224569897321202) (.w4 218953466628738645 0 0 0))))))))
def a7 : List (Nat × Nat) := [(113,1544885719144089530607912655058399119644592419616661405713),(810,227104538007213515334823978666492315416375949544688089871719776280),(1161,23203278857567491770183101014985546221926985621521),(1501,16120663969162012227468712091871553051069130759873013148385312),(1559,340321916241031252506684094132749046276154),(764,2776761315910433359658078501519593454357086232),(1140,286617645665224945920885476309730040530116130214633516),(542,347127563579445063668933891783481646800954),(1344,3579616725612917440661056897981893759440642065),(1347,3151095215030799057677408001268751635106273232238529576965),(727,7564065870968011628572),(1673,4158389197055772062490830959927324),(2297,37783101264002721205329925),(2076,4158389189196278355855506460082181),(484,7564065870964857462812),(1555,12756296866423313953088919433709941703190948063731346814795782)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123223881176782925 239890848102419914 26529800506640186 68191228034091870) (.w4 132226901257034342 292246739918297167 52566162718525022 323351567337198782)) (.seq (.w4 218921065405812310 126037741709894662 26529800506640186 68191228034091870) (.w4 218960475857558118 66079281089421769 75085728691980130 137855507410917978))) (.seq (.seq (.w4 171601427329126282 128564213195677850 218918234944117338 127445116600655250) (.w4 25688528022998526 128284293052957426 143453367122986898 24278395828900114)) (.seq (.w4 255231328520313394 315613071438323454 124492210613977570 65094977573034658) (.w4 102387332403760722 237778067607455626 273531891052812366 224271563836826610)))) (.seq (.seq (.seq (.w4 70375227590374 126031556875853386 5564397757367766 54254317071172238) (.w4 20064036596818282 52570792847676098 293122182863192670 260153975349516521)) (.seq (.w4 134060246600319038 40181294080266214 228770391713320782 206928237726080110) (.w4 76706160774906 249887620523958410 35115607778591762 128566833307261286))) (.seq (.seq (.w4 68191228174729698 67908962780775154 237779875693137490 239890848102419914) (.w4 31599462768807374 164880700042317390 66078915900148994 228778234221366318)) (.seq (.w4 261423821072827354 237782671935607038 138704115848121802 143448758425551314) (.seq (.w4 31601061594209978 181908359835325439 123781350577737274 127721656690346410) (.w4 128850588847117310 138137751354677374 124492210718838626 87330959567294310)))))) (.seq (.seq (.seq (.seq (.w4 309554122233809598 122934931797023394 237781194301574706 122934931750489514) (.w4 78325465445109298 121531161391993586 126597311566254970 324476264548863306)) (.seq (.w4 24278000588099026 102670834615779330 66079826421025838 239894305369039454) (.w4 125048493746785730 127300951700084938 239890848102422042 223322466115325414))) (.seq (.seq (.w4 126600184770272381 184721400347823354 138701070544211458 239890104884596174) (.w4 37225067832741254 123504402499177318 180042201910019034 127723202845282790)) (.seq (.w4 170647874791869966 220609782013431030 66079491440971010 92966557934881838) (.seq (.w4 124492210718838354 38633357554293410 38352101595744010 493184686948358) (.w4 37928776789066798 127550082372405130 127869867356657434 271420795565835782))))) (.seq (.seq (.seq (.w4 126876656347585622 224270704881241614 237782719055594474 122093565975274502) (.w4 37928776758002130 72303667904934 37365809613046818 132335156976486282)) (.seq (.w4 34982583790539562 22871012441790822 67906978445459830 16399699227908710) (.w4 126598551785407194 216950023138255646 258323782401592882 172900705523932258))) (.seq (.seq (.w4 492785260758214 324474490747028526 100138543454031314 128705216947755682) (.w4 31599463039474278 231729439348035150 109706888741457154 228772693882637158)) (.seq (.w4 35255808164695634 260580130582105542 138560273001685790 25691912698796646) (.seq (.w4 118862521116364226 237777062585770590 239890409828975322 266066238327006039) (.w4 128818107019895390 169384772162491206 124208089898749034 66501028574897158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318563211246768854 250305516547151862 75648983697267222 137853493135738710) (.w4 100144625127591818 109566623841586234 250344063878374230 271416139921694861)) (.seq (.w4 59330538878212082 208934682153656262 70375198890214 128993546711663654) (.w4 127722631790796170 26251443769118282 123357183809225458 237780197807036542))) (.seq (.seq (.w4 122093565975274502 208896350641783514 250305486397834986 186974046344909426) (.w4 83812440711433226 123218160272213850 138701225163427666 239895452098432462)) (.seq (.w4 128707072460392334 35261997385715230 236513241778848474 273247478522944102) (.w4 37226218868768786 191055003933777207 304344842364849202 66076669641690118)))) (.seq (.seq (.seq (.w4 122938179818299626 43986110972109390 122094042621608626 246083396174154526) (.w4 127866366990556470 324474078417590850 239893781381324434 237776770527986666)) (.seq (.w4 135745445992240439 38216917746257586 263109853497196546 124345370162695626) (.w4 25688527995215506 220609893720200994 129556114497411746 127297425592325431))) (.seq (.seq (.w4 232850889810182190 127724783391154958 246088124947437802 60729418138584082) (.w4 61856000922943542 1196545711081186 136163526426689558 15551494737694482)) (.seq (.w4 173890076786622898 143063739404456294 129549156709240830 124492210613063502) (.seq (.w4 275355951951842766 35257380153789842 236515707904134738 127867329148030494) (.w4 500485200779878 298578724322084598 62002931880496818 264414926409630782)))))) (.seq (.seq (.seq (.seq (.w4 122943484055851725 282257573461167602 50744482594229926 264375374045578598) (.w4 137853488912207406 125189777726443402 143204743157975838 142362190920880106)) (.seq (.w4 255236830492432162 25688527995213110 324478682622660046 237782719055993410) (.w4 224274122546191010 37366947767320586 143350527320726874 191058929498132454))) (.seq (.seq (.w4 35264033113839394 124345370162695762 128711651049931482 239894305454362142) (.w4 146018161541423567 304495003085113174 239889125620386202 220609893615341006)) (.seq (.w4 37199174754831946 208362970625017614 124208089939903178 34980586743997446) (.seq (.w4 313355602077586743 100138397411119718 142364084025134138 208931735688387670) (.w4 304348759356542478 125049710234373130 111821653308933974 324474550876572782))))) (.seq (.seq (.seq (.w4 34976321841335762 128989268954123694 304492537704030766 128705217188928066) (.w4 237783307553541662 127299427107904903 248055327345806782 324474069933300562)) (.seq (.w4 305583353142249394 211125813321302 37226206018994178 185566310559324610) (.w4 124351473256699754 110130844914486046 191060535803447694 275360113943320934))) (.seq (.seq (.w4 220609893619794650 190320385264392866 93807340711774434 105489909555727446) (.w4 70725993318126978 91834258539485102 94227160910734290 66078275926165938)) (.seq (.w4 139545461267961682 86070369617906706 34979096338959418 275360113943320934) (.seq (.w4 137997314381516362 124205109243875170 123920142442106726 220609893723343646) (.w4 203864485237594726 247699090 0 0))))))))
def a8 : List (Nat × Nat) := [(2011,29324186726981793280096479851225445609386723876868),(182,923347884639264796),(482,435598818354571873189098252368367587819537),(1279,4192983874716688252937888419976246750410711081),(2261,4888568330349350429324074719649853),(1890,344405803145133366871857434787723533484090),(1203,27119041271521938929311695691950912364916061089657612235448352),(1778,239474444637820330453760572554952689308481262159511584),(1567,4564049776690923576415384617754628),(1680,596755108650782009792849387550),(1869,3579386674459900417362827692441564794086080518),(1357,33234229397886991787657821442405539844),(2187,42041723984548031686748589901690839152),(1648,29232541863601056587078222759857700369585846722592),(2163,4564049776690923576415387772264452),(1889,31973537494695156623397613199100438658353759109127)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 288731974777249157 273243141615980526 48626350603044438 492600550425674) (.w4 37648431587852290 123082911492801570 152321473757777354 142219185763456306)) (.seq (.w4 13167293996797934 634497919549546 37366956357124102 31177259144938530) (.w4 71152101347102242 122093561678334282 68047359699258770 314903340877912995))) (.seq (.seq (.w4 170083833924618774 110411890517546414 106893427666654402 248896264722385678) (.w4 295485866586607150 228770864014231934 124205104946945610 125189790611612678)) (.seq (.w4 25692715839064862 220609893564485038 83638354025978470 228778234257016662) (.w4 167126843343834706 127160102471670434 128815087786072190 117166327887895282)))) (.seq (.seq (.seq (.w4 243266765227886614 128010192535358510 36528741981949522 296322783914296338) (.w4 191051920172980582 124208957559868978 25691912512545798 237782719055990210)) (.seq (.w4 24282831492981198 17663690807509130 152525032592183534 301811546051780957) (.w4 66782148241982498 68052006819007882 127724285169962874 94649747051974894))) (.seq (.seq (.w4 141515867611531806 72834766321550038 127866968250714086 98166418971496022) (.w4 75653390268960242 77060872405190762 167129660960737198 138140577300423118)) (.seq (.w4 139686185716748126 138700593974942310 220648518234082754 146581420823094269) (.seq (.w4 246229773052743738 129129778833329358 137854356326649426 100138504812695378) (.w4 237779880061373978 43000002660768418 324231245152060630 76916947982552609)))))) (.seq (.seq (.seq (.seq (.w4 75931510804126266 146165753834964830 137855726449664690 124205053407465310) (.w4 104359903600119654 236513229707742762 323527557823142562 233698200834083269)) (.seq (.w4 31177251472743566 102671332982719358 323489057677184594 37648409888624206) (.w4 25410931643056142 128711650911912402 124205044808095710 25688386344395782))) (.seq (.seq (.w4 127022904105700838 323527557822879870 128707484853278545 75929848567105374) (.w4 234963356495841394 237780197920153178 304528061297790822 117171825446032529)) (.seq (.w4 109292106550021066 128992889666210662 128705517612762074 104366139977442282) (.seq (.w4 25691848102186538 239890104887479746 127130429797895706 42997856194075042) (.w4 309552296803764054 296329763320692738 35959495606472274 124345370162693106))))) (.seq (.seq (.seq (.w4 239890104887479746 208362635589523582 237779914607496754 128847139952034815) (.w4 66079826500720258 123926679490077278 88005987745861146 112804698457967290)) (.seq (.w4 123779593938607246 265360536476124190 92685508277371594 124208089949867862) (.w4 127022904128381958 208362635589523582 73502840964981198 217939506278501050))) (.seq (.seq (.w4 128849055506172062 127157293568164722 71504967959582 124208089844227446) (.w4 100138517684364294 208362635589524130 493729194937378 25263326501995550)) (.seq (.w4 236093027382660638 117169944264774374 98871326226582670 228771624435779414) (.seq (.w4 109285346329170574 124205109243612006 124345803768144902 239890104887479746) (.w4 25692715760946714 237779914607499042 71504797534663 123360306502239090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109572361890898646 266208758424866250 109993603616015066 101830235548785314) (.w4 125190215826081950 241438913012206735 113648414663708174 11614753480315182)) (.seq (.w4 202170340679024982 142360305346219554 127156396006251606 220048159056794302) (.w4 9078261670806590 228769554220384258 324474069840891742 123923084496801234))) (.seq (.seq (.w4 266208835525348838 128854462945100506 64391341652117302 127861105616948818) (.w4 202211907387725950 6264134679335193 123360289322369026 109572361890894798)) (.seq (.w4 129130577711011442 88035235363751734 124492210617254910 239890104887479758) (.w4 25692715760946714 304492812523083554 269451419989476351 125189721891868190)))) (.seq (.seq (.seq (.w4 129128632108518802 26678797097043758 208371753762620414 239890848083811726) (.w4 269484362294690522 167836822994621093 128145522670111366 113086456720070806)) (.seq (.w4 218776500925570134 138560281418732170 100138504799325642 128847157131808282) (.w4 64672816628827970 38211364128489730 35959242447060994 266211318225377406))) (.seq (.seq (.w4 25691912512545230 269485328764702258 215123437913312525 102676220683160622) (.w4 65093062021942870 237780197920146430 36000345126410914 110552640986223129)) (.seq (.w4 492991599910379 131106863860228066 311101010586442838 228768875658420890) (.seq (.w4 236372492436315626 128986984027590218 237780197888828354 123923084496801234) (.w4 127022904105700838 304493680101234814 285318838256337626 311100220394638990)))))) (.seq (.seq (.seq (.seq (.w4 228778285931766426 66224871787926042 307866616881024542 64672812356668450) (.w4 35967192275814182 127024875516272014 324477535878977662 100135506910055886)) (.seq (.w4 267616213742361250 25688390643556910 220613333861993958 127271270381456970) (.w4 128151093165492382 248059304485525994 275355011318748266 64396607350836766))) (.seq (.seq (.w4 124204761323741742 239890104886830086 220610048241765978 228769854842408534) (.w4 232572592104899290 251154932124552690 138704115848125030 228769584061940706)) (.seq (.w4 127586657378803795 291119431096146774 304487529843592734 123923153216414726) (.seq (.w4 220613333861993958 228769854842408534 36636224694715098 26107871504966154) (.w4 127581718131023291 124489564911501758 291157999900099290 128850606086491677))))) (.seq (.seq (.seq (.w4 128713828454179198 304489432535866810 100138517684364294 132226901257034402) (.w4 34980522323810430 305726302339275110 124208089977528702 34977301101088346)) (.seq (.w4 53243351498162890 13862662106711546 166709699161952894 239890848102420002) (.w4 129975028422217166 25685659047366314 128989243238843082 106437814252670538))) (.seq (.seq (.w4 242988365397298370 292950169472669275 42999913458375234 9219626231598526) (.w4 37085069099466934 128848303768010758 128993765882667506 124210228774504234)) (.seq (.w4 125189790611612678 132226828345608990 25122425535532630 237779914536980018) (.seq (.w4 16404320615309871 239894305368777262 42859930978845402 279293547828807246) (.w4 5367752367922 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1938,1275132081294649503807551058789771690587452709422380589072),(2099,29322246431471786344349266120493271387417815941124),(1768,3310346031076409183273710282110529228341556133998772035615),(1083,1940337714491487679415014090240800556352520208),(1527,37388695770652046934204614352696778782),(2303,5865379126569668397156997985471626761656737806),(2298,344404972113915156734109494591744163979329),(1187,1563331797620134646538897677620605453058880955024345915406),(803,5192913420684660392448902042902673),(1914,348491517757982390885814869622452584079472),(1567,68009641419215851670216708),(1902,21269940033032515639705661613990453253),(2068,68009641419209254600450081),(2163,5152289174310030503954884586528833),(1430,5132066191873631594200765920649363),(2187,42207552915947769408769544071269588997),(1249,53152502547931592233778822225137125039129827788098786016600022796990112940037)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127158431869245905 267753550500138538 127860775109199662 124492210710454734) (.w4 125186779839401830 132226819755674398 237779927414283666 70959593595343)) (.seq (.w4 71151375525941822 128706449648321238 236511425985056242 127863192953493970) (.w4 16404801652067870 137715839390122430 124492210718838610 239890104794812262))) (.seq (.seq (.w4 279336858361990750 144756261581168797 125610706142302178 124492210616211922) (.w4 122093565881031330 132226690798650074 304494079533981074 25547794829219966)) (.seq (.w4 150913527747644978 48211564365808014 122094137117449630 242705729911492266) (.w4 128988276847743622 37233937128951330 289428601160400914 144190150355389386)))) (.seq (.seq (.seq (.w4 274799234128742230 294079557119708658 324474550876576822 25688317624782290) (.w4 239890104887479746 266349731955150426 220615305418837418 127860787827640110)) (.seq (.w4 135186519313586790 67911020143648386 254105415976820186 124492210616468182) (.w4 25688317624785570 129834278051843522 220615305418837674 254143976065140526))) (.seq (.seq (.w4 144053205381225905 268879781167436506 124492210615819718 25688317624785570) (.w4 64672906846998106 83635326072065622 123928805432297302 248900168887603831)) (.seq (.w4 81560430592591846 248932041944532914 126597187087048617 125611577877795754) (.seq (.w4 304350034980312386 75649438779902982 218780323562981206 128986984247923818) (.w4 64676630525973110 139967652103655246 239890848102419914 129271164796997006)))))) (.seq (.seq (.seq (.seq (.w4 266349731957247594 237779927492402946 247209690278893694 66220924708391470) (.w4 137997005185291370 145180621401296782 128705217061657250 252525783728724582)) (.seq (.w4 102676117526875186 109567929418714962 31177237642709402 230882020872100234) (.w4 137861657893996374 138701070544473938 86485263313079070 279295510622968690))) (.seq (.seq (.w4 324474069917306454 128712552856749034 239890830903942198 63234025060112998) (.w4 108299453747760654 144756845513998354 81847424538578914 252557256203373618)) (.seq (.w4 124345370162699122 279301673989901086 25685667616200830 128712552856749862) (.w4 239890830903942198 64396607406411350 124492210745183826 132086077864352418)))) (.seq (.seq (.seq (.w4 304489496894705326 266106662691737162 253970669743177913 21325665942572594) (.w4 71444665803606 123929260578644234 109567890756537950 144048700071284298)) (.seq (.w4 279301665526587010 124345516009660878 220609975327722962 318320270658833806) (.w4 128001804397642781 185284805637112530 117171825440263714 309554122223586410))) (.seq (.seq (.w4 124205096324238686 100138543453643782 254105463075184386 268179100257952206) (.w4 237779927414283658 318278613860817570 162207594047771795 128986984026936426)) (.seq (.w4 266068102535124114 304494079656005194 324474069933297238 324303650983707354) (.seq (.w4 312370791860996754 127863888689046202 111261207425912242 109567491313311214) (.w4 124486098980376062 239890104886297306 117559211220998270 215120904009615198))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137997314348485678 99295278332679811 117730484631439190 178423745596428110) (.w4 186973118600647197 139967639189397962 252416586483076558 190773550464835866)) (.seq (.w4 105909416152074398 98871326274424942 127586657338459990 145174509677648726) (.w4 100138543454031718 268882852038642578 220615305347534418 25691912647544394))) (.seq (.seq (.w4 37370760884492902 216110236771614726 66361619226500494 137997314448497106) (.w4 122093565881028042 65092164376792666 202736288563793438 269445849409331662)) (.seq (.w4 254143975968807586 266206099595926645 211881068374334154 235105339512131122) (.w4 279297357553933366 123923084496806918 127157396741492314 304491743077277146)))) (.seq (.seq (.seq (.w4 239895271736416382 37339143444038362 266209918002595562 273952695945334322) (.w4 124908757998967862 123923084496801226 65092164376792666 202736288563793438)) (.seq (.w4 269445849409331662 211922729462209186 43559994295128305 37647280283000638) (.w4 127860787858703394 127579952858470398 232576454206623802 66079268149334126))) (.seq (.seq (.w4 140112693217663354 138701225148878282 266348752698281422 127158307184249746) (.w4 304491743077277146 239895271736416382 152603146407051994 281405937312007362)) (.seq (.w4 37226214573801486 216106315371188746 66361619190712686 109148332674849846) (.seq (.w4 65099294017789698 128710620121465834 237780197920153066 124345803768139210) (.w4 239890104887476954 269486398195572114 94790604785392001 128853328965995966)))))) (.seq (.seq (.seq (.seq (.w4 127017578373126218 124209004883026442 100138504799331334 266206026620541054) (.w4 25691848188694058 195420464572728010 91839433943616942 239891256017749854)) (.seq (.w4 304489784580575078 242146400418500446 111682127038450874 119984479240916842) (.w4 121670077801368630 25130985372852358 124492210627874222 100138543454031902))) (.seq (.seq (.w4 104219982245596846 106194657892049358 139972720097692778 66361361557687062) (.w4 266209170567927634 138704115762531882 128672799616997990 138982515559963054)) (.seq (.w4 95078002587536978 266208509133655110 71146212794239766 232570716056129066) (.seq (.w4 137997314536314706 138706697042726794 104222842581618114 228769854844379598) (.w4 108406098782658026 198232053123714314 292953678501973414 275356214114582530))))) (.seq (.seq (.seq (.w4 124345370162698818 132225926295651034 98168231483219346 127860775045893182) (.w4 92679541382290022 127300809900365918 123778623261318982 218785769469709338)) (.seq (.w4 127022143864114770 124209004883026442 124345803787412486 266349731927494118) (.w4 125608992221236114 128708335102135358 123926533347413010 228771834824297190))) (.seq (.seq (.w4 237782719221145066 15700590224247575 239894305341902230 267580198372180698) (.w4 273392116860917726 324474173040563254 125189777724476882 304492288641403678)) (.seq (.w4 16404140321342434 25691848065093150 313221109487541695 25974242362723890) (.seq (.w4 228771834719306194 237782719221145066 123920142551813586 34982785939839103) (.w4 115338307261533790 311951624700503006 290560674 0))))))))
def a10 : List (Nat × Nat) := [(1181,626460229353574815728860815505),(1267,153843928045711829102649489),(1567,8301958181056622518337),(2216,12806544336207463867074525710106813590325498595806869249466373)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128567477621818073 237779888642660478 123781767191896739 36809439561977390) (.w4 212246687718226 65234645693304374 91835147789604738 323064929714638030)) (.seq (.w4 138560281462119922 138701225335131594 128564200386661838 239890422622394494) (.w4 311951899405912718 131096972825763315 25975560831704150 228769854910964378))) (.seq (.seq (.w4 138002627368001010 122093565975274502 237782719057297878 34979980254479066) (.w4 30613687339096175 127727424833520510 271556761325473358 258465529149196102)) (.seq (.w4 37228125949595082 228772131056066030 123224714108803182 128705216947880054) (.w4 127165840547717914 124486103259352646 258506838386088610 66079826480666933)))) (.seq (.seq (.seq (.w4 128010192551087310 258465473286180434 109993062544116778 296326709479803682) (.w4 123216446300562202 145174518439289506 16540436716264098 127157104766029382)) (.seq (.w4 31599497395149414 226660110955646510 309554122206024270 34695568423456310) (.w4 172481684097401834 296329763201549346 268176059306546486 318842757746069042))) (.seq (.seq (.w4 138560273086746198 122097092035945478 220609936465006018 311987083777344218) (.w4 31600597762772525 31638006974320062 175011445609667633 177550140654558766)) (.seq (.w4 21322908490073742 37928755259441174 31603518302389286 124345370162695758) (.seq (.w4 66078915842343382 239888124911100510 25685659137281474 220609936569861938) (.w4 19774198307330662 37647306068787214 122519935863819834 241016726316190194)))))) (.seq (.seq (.seq (.seq (.w4 233698041949264542 129128623416746918 220609936465011718 34695697267884754) (.w4 309554122206021814 239894305281740370 25685659137281474 91270286361004215)) (.seq (.w4 137855275589766350 123923587020689246 47507065170860003 132231015849467522) (.w4 142223046914150058 215121191656687410 35255808252516710 124492210625908166))) (.seq (.seq (.w4 123923084496804514 25691324105818582 237785506490158622 65656944165165027) (.w4 124206097097363030 127160102671164422 95218807711439462 123219452997209546)) (.seq (.w4 324371982752613074 267228641159093673 2894436603596465 256318240009165158) (.seq (.w4 122098200144842474 134058270061724738 60588667868876782 129556608446931431) (.w4 256357477661483494 129128623401143722 6689731578110978 24277618342036546))))) (.seq (.seq (.seq (.w4 211121503404638 37366952231632898 137996975111078946 124348891849630726) (.w4 220609936465006018 123225190968918746 215124507416789714 189226541818483495)) (.seq (.w4 128987336215040218 123216446497035046 128564479559934982 215159691788884094) (.w4 215121153183523685 237779867369803306 295452693504137890 315322744354181674))) (.seq (.seq (.w4 237777127102152710 46796290782858638 68055926989752126 210024870476712206) (.w4 84519701571898562 138560268630167374 224162535931317698 66080182929530605)) (.seq (.w4 224126952307760818 127728623267417674 36669625501158834 137853445794107946) (.seq (.w4 124492210613063562 16540380881686374 121809080208526918 110557640141638438) (.w4 237779888805710478 306500585176242850 123357205421952585 128678872900246118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 220716878135497554 273251035722486426 37366956357255186 174023908207297554) (.w4 122936698180274006 124205104946944226 122093565881033734 121815028652507606)) (.seq (.w4 270153951936580390 71285593017746402 313494776197882626 110552198468930766) (.w4 127869528120695142 237785338987748002 125050672510574171 50321991054991374))) (.seq (.seq (.w4 37788017771480482 65661548321768482 86063592031718958 111960303675186778) (.w4 228778354393810778 306459817386118350 324473653188566526 123923153323888082)) (.seq (.w4 25691324105818582 270188049736475298 50318220015636145 634016665502258) (.w4 37648431333965838 267761049530336294 85783427113225774 124204598092564862)))) (.seq (.seq (.seq (.w4 25685096399315974 127869528189248110 128571939922577202 309948487317002366) (.w4 132372157051244306 50321990996922350 634497707082818 37366956357124102)) (.seq (.w4 34978946199913506 16540449601034854 182052280151220843 37793008523083794) (.w4 128986984170980390 124491768328819318 310118120163577282 64817935005850274))) (.seq (.seq (.w4 16540449736953430 25691848177552966 317829894108161030 294493200877946250) (.w4 63411380494868974 35263826836391138 26113785714118226 239896512975544938)) (.seq (.w4 129128623652408882 128564200387059198 324471063456192638 162772523077182114) (.seq (.w4 166291068506802534 273814156442569786 122093565973302866 290272373301485159) (.w4 634660915447190 37648431333834766 233417034228139042 36806785442972526)))))) (.seq (.seq (.seq (.seq (.w4 111960071750096746 313354038684224506 228769854875962402 309978245952770678) (.w4 310117033677365766 127862123693805142 145174518439284170 128564200387055462)) (.seq (.w4 121809080224520318 270188114332420902 276482208422235725 123928805565859670) (.w4 237782719057297878 239896568790188762 294467462262758910 50737799697732154))) (.seq (.seq (.w4 297739530381889310 127726252440227410 36669625501160110 124492210613068642) (.w4 239890113474268558 64817922120031742 128713952911363534 25691848177552966)) (.seq (.w4 121142612860641891 31180335259256718 124201956764228354 270146392744993798) (.seq (.w4 197527407929919282 239889160008306146 139967360045879130 47925008463368078) (.w4 237782719057306210 281968861602551279 634660915447190 37648431333834766))))) (.seq (.seq (.seq (.w4 124491759709783074 121809080018472398 64816934449908518 309735284050693702) (.w4 267192761083173281 128992889666210850 137994183254279130 25688824536567694)) (.seq (.w4 239896568790191554 127581439041246679 173603623070177894 269586355056217654) (.w4 127726252253841294 227644006482903754 324474069829879614 128564200387055058))) (.seq (.seq (.w4 100419915259648126 129133691562302974 237779914507100770 230707624902992546) (.w4 91241305012379118 92679104356359166 31033550456950330 137997310086811182)) (.seq (.w4 115338153647345506 66783822035127742 128007495229311210 78604556644456946) (.seq (.w4 111960110169655994 122796102315478006 65517078373141066 124205044862354462) (.w4 128564200400430086 123218735538182270 25125290347924534 3748683782502))))))))
def a11 : List (Nat × Nat) := [(1563,85736747369539963802001383342223794190),(224,8843757045304680923536732797214772),(2304,42374274310506456184371926331793350703),(1898,5132046387854837948305022106361914),(20,3613129108193348863878627339395980249050259460),(1821,47321846936229580241821455633519557492360752537604),(2169,5731637264177385926473046153757741091314417670),(2216,7564065892960593641537),(1592,42373767267597526069922065090790670382),(1236,10060706589303460040237732831846512),(1945,1544911167998905163991573040601288546558582961232731676688),(2264,240221180440982932883674755906351124455218260832657424),(1919,7564065892960592994350),(2200,507615869297731026706477097020),(1397,72845344697674368369041469),(1640,631411989510774890218938048542),(860,61964827795133181836787777),(1915,5172640919436472867694311124394129),(658,42374274431828510076392219330887557177),(872,239475723764012429597518986438289504350465657521274927)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129130341499735633 237779914507100770 122836887375258274 37231424369139941) (.w4 228769554087617010 230883545586408942 128710435606171222 124348891849630726)) (.seq (.w4 237782719057297878 270149369432441562 127724560054654423 71146376207733834) (.w4 66080062684856658 143909367071314766 109706948876247646 228777336580546178))) (.seq (.seq (.w4 132231041696473078 142221590803058346 296323183358446978 70375187219682) (.w4 124201969527227442 122093565867795462 100416981788462530 220609936510750126)) (.seq (.w4 270151611138644582 239896568911695250 260016440916676114 66078915919152002) (.w4 228772693696520798 162489408448824282 324474069819267378 65654822164696514)))) (.seq (.seq (.seq (.w4 25551110689197638 311951689085031894 63543110421551778 35262444138464290) (.w4 230886775401815602 239890848102419914 220609936465006030 25553373955431014)) (.seq (.w4 222972887047280086 211317345457341910 35256169113650214 25545857853489622) (.w4 159531026424436931 63411380395118774 70383799174218 123222927437005870))) (.seq (.seq (.w4 128816912976252414 87328575955733638 123782527569561430 36525164274194790) (.w4 128992833865194758 25553374051768514 16544899254650698 138137626744917574)) (.seq (.w4 324474069933297506 25688386451869138 242709214049769599 162061526447622166) (.seq (.w4 16258957448515106 127160214230860246 153058875535858926 324474069840629598) (.w4 220609927891589794 127127994369907302 239894305264180882 141519942518801114)))))) (.seq (.seq (.seq (.seq (.w4 127724435620304034 124201784838131254 25691324105556942 128566829014651630) (.w4 237779914444049442 164420890543590506 101828037510763682 111820253206486174)) (.seq (.w4 138135895735471050 239892252383317834 128989243239500646 16294141922315850) (.w4 67345115271727105 128004188298610522 137715847985038194 237779871489527642))) (.seq (.seq (.w4 183169856141040283 268183073224860670 257764418743508130 66501484856677990) (.w4 185847270124226394 199076284806273690 124492210625908258 170504251087719886)) (.seq (.w4 128571647846320998 128711753975008798 169242770983983718 68612547191969382) (.seq (.w4 127724942291044186 239606525289500214 106899410446781490 139967639104980822) (.w4 170507407798898062 109286583256160930 16297620744244818 138279691262036433))))) (.seq (.seq (.seq (.w4 63551073302712162 127869403605832330 121531148597528770 99012403101113490) (.w4 96197069134825306 66084649794341334 123078844253670958 30752092570193846)) (.seq (.w4 124492210613066498 220609927891586510 260578794890789594 246224163845508542) (.w4 128989041479713230 201294112605015622 16259498613213342 102675949921701310))) (.seq (.seq (.w4 170507403599875662 64389374520135238 124207690507159346 128283266683839494) (.w4 237779927232747646 139404951298022639 71427524697327570 66787443748046686)) (.seq (.w4 237779871446534990 114356125474065798 257345908522289774 94368065880656854) (.seq (.w4 66219936828164534 112663784954335166 120546402723630190 26110706187569346) (.w4 139543296534053578 138700585211858774 220609927891586446 128145260687852250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 230036376171250538 123364480952372782 128673508484127394 99018110949070054) (.w4 232852195327547750 145879421121005542 124345842435297346 121815552742202718)) (.seq (.w4 228769554092299495 185993878880323506 106611888043919190 124345842435166030) (.w4 155486996831214942 155450081458850753 188242599112149758 121952751070678910))) (.seq (.seq (.w4 264516695745829258 139583724963043942 13019383814231785 128987722894999554) (.w4 324473958154702410 122093565975268818 237782719057035546 62001161291662042)) (.seq (.w4 207939641204606014 26114228061013658 124348891849630726 9923094621916558) (.w4 25691848177552958 62001785124198123 207939641204606014 124492210617517722)))) (.seq (.seq (.seq (.w4 9923038869396130 25691848177552958 105349124766340887 109290083793306314) (.w4 128707721133758230 77057668437710570 36243702280556370 230036376171250690)) (.seq (.w4 123364480952372782 127825411356957346 104364013888275158 102674343688215106) (.w4 36241004928503678 237783307594436050 128705212756558851 239894305505353810))) (.seq (.seq (.w4 99013803355971667 111960084399851350 25125539567310898 124345842435293902) (.w4 109289916278578526 13160855692808735 122089988236181746 87189311567337191)) (.seq (.w4 128004188159286418 70442920523405030 237780215100279742 233275520241044966) (.seq (.w4 78886293617023463 221175351789293502 105344151309585010 127726290906847718) (.w4 152774252527026910 304348072113277686 117306889214822666 78604556656511742)))))) (.seq (.seq (.seq (.seq (.w4 66219936827770722 111960110212123766 110134199405711410 9926973062711218) (.w4 310681138824809874 64391328790288962 36100289100844570 124205104947072846)) (.seq (.w4 124345803768144902 220609927891586446 264519874022933210 260584344051194530) (.w4 169521231826420739 114211192959734522 66359759516272750 77624131567159334))) (.seq (.seq (.w4 36806763891199422 128847139992967514 139826919052477442 124205109242564442) (.w4 34276899321488390 129127429603003966 242816237241309798 78886066011050706)) (.seq (.w4 318422478086932310 128847139992962070 324474069842333574 128283266576224286) (.seq (.w4 25685092108802174 127863369007173166 260576269411091154 202420974586501734) (.w4 170083709387611294 107737908231473346 90286206423042551 124484428169906695))))) (.seq (.seq (.seq (.w4 84517330881122887 90288121833654438 205972447470227794 115058602772859154) (.w4 99575245775899606 67627307427498250 66501729671515366 112240167835469654)) (.seq (.w4 310681422295796842 173040420672707126 128708330886335530 26529817685465446) (.w4 127156821116388066 137715899534090322 324474069842333578 220606796942217246))) (.seq (.seq (.w4 239895001279958450 76776183893170790 226520898368897898 260583532159771390) (.w4 246083396187784214 128283266580678450 128564200573442174 318844660436501210)) (.seq (.w4 173079247298175058 248477037470229433 128144771018459798 127298026761162318) (.seq (.w4 123360641368923038 124201956850212190 129128623627636270 324477011883918286) (.w4 88834518 0 0 0))))))))
def a12 : List (Nat × Nat) := [(1567,923347887324291137),(1596,96721629635041303061864496),(1851,96723437438507663067979824),(1634,338958626209889927069085869796130068504600),(1465,206906301792685051779630052933093183029256),(641,1247920940039705215139637960857),(1169,1143928535687925635448348991647),(2068,96723437528582407951900737),(1229,10912728725165423130979923748085825),(677,13694412881018957220186891137920603977719360384528012358210943463719288861)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123216454975426117 318844660436503610 71150121356828754 95390113456655466) (.w4 242705683529009153 315467012334754138 72834766326794902 127158436161587030)) (.seq (.w4 123360628477469542 123785942022954334 246083396187784214 128283266580678450) (.w4 128564200573442174 173079182676140114 104929085580711225 137857483064150798))) (.seq (.seq (.w4 73223431902269318 76774483956139874 138137566472116238 136172579210235738) (.w4 191195711305490970 139967639182582218 122093565867792998 122943530294152702)) (.seq (.w4 33286432743687082 297730158941242114 31180777641805466 155728214974595946) (.w4 123360134543380322 36806630852074846 34277088283790794 228770864040322054)))) (.seq (.seq (.seq (.w4 64810397234567062 128286161539501638 127860783530842238 155768471827190582) (.w4 50603985473572993 492604872656086 14989008528277510 69176368959134686)) (.seq (.w4 127164629488307586 126035701603566290 128286015355429894 239895001279961214) (.w4 128565673468953046 173079182772478034 69322831704953497 63265690993599231))) (.seq (.seq (.w4 175437815759442370 27092982322235146 297737090840461918 31737242103514778) (.w4 71573330151411282 228770902656361214 25544650971352626 127724551464616690)) (.seq (.w4 64810736750759358 264524993623425494 124205062111563186 124348891849630726) (.seq (.w4 220609927891586446 260617900529484506 279856815613875797 129554684410274070) (.w4 297176065129648110 34276834892127830 37506551419306002 71917120848970)))))) (.seq (.seq (.seq (.seq (.w4 37365809604264994 150520399625756295 299568134436888122 124345370162693938) (.w4 129133378046722778 37225067876522598 239890113474272494 120267697963704643)) (.seq (.w4 132363919436485754 143204790425164886 25688386451869702 14855061574192702) (.w4 212276645789698 37928776789066790 25553252634037094 234824332699045426))) (.seq (.seq (.w4 77056959809395266 71917209062802 42858488709973026 239890848021678886) (.w4 121809445075748054 9928857401134542 273246964020874794 305194966662579254)) (.seq (.w4 124348891849630726 25691324105556942 38633593752850006 128571647779209218) (.seq (.w4 168085060400128322 284223397163896590 246220538839637350 128707566499861706) (.w4 127017548248452690 324479421360841186 122093565975268818 25691324105556942))))) (.seq (.seq (.seq (.w4 38632893894037078 38352101595743458 299602880503152646 43566655809719881) (.w4 15692734729096774 129127429620965698 168084888622668390 273207155136601686)) (.seq (.w4 254669644764909538 25407018883293462 37506551504380934 143485822926651998) (.w4 16404320720326098 37788035229748766 25691324105556942 71547934150094))) (.seq (.seq (.w4 169069342371546146 129549904133168202 48343630056821447 134619494398365154) (.w4 135742954761946882 54259169082969486 64670523279872710 100143156435029502)) (.seq (.w4 33285066985770566 13160890091242854 57070191842100290 129129834614292494) (.seq (.w4 311386033085546506 239890847933861466 299563624482545298 128283266495610898) (.w4 71547736627326 237779781422613538 298020236718015847 282112884703695106))))))) (.seq (.seq (.seq (.seq (.seq (.w4 290280800100352722 142219185545743846 324474550881815450 355784576798162) (.w4 38633181472818218 37225067859739874 299563624482545298 34277530581663762)) (.seq (.w4 124342354998922814 20758827896117862 282147691124169838 125192307406479037) (.w4 124913130296386406 135741619145349354 255657831780916310 143204790425161442))) (.seq (.seq (.w4 299563624482538854 1759620219602238 37365805306020982 137997048207574050) (.w4 122093565975268818 237782719057036238 69460939731600090 229088627186933106)) (.seq (.w4 200625187429355081 36810362979945918 324474069840498942 128283266589593630) (.w4 25685092209989758 103133346947730502 218080754973876073 219907945550513158)))) (.seq (.seq (.seq (.w4 65095690478756862 43136592112454514 492592159720482 15270479360360450) (.w4 132368012421439630 157283418364910678 258332707417293150 229054155695397166)) (.seq (.w4 124345370162695730 33433105648258446 38351796674298070 100135223575119078) (.w4 127164122776014406 13165687641935698 296506024585790170 12322319211239261))) (.seq (.seq (.w4 34273304307898670 210444037708776374 34273304540153546 268704916891698102) (.w4 61158227863602958 122097092222195442 16403869730803262 237779867103206498)) (.seq (.w4 206717233485254482 245798335006711633 78570221934822 25409423950152738) (.seq (.w4 138000909416598958 124348891849630726 25691324105556942 1901186822376990) (.w4 264208498473109222 127723035340637030 185850289601711666 111819570401446966)))))) (.seq (.seq (.seq (.seq (.w4 128567623518981710 104640339141135862 127017574018647862 127587821256509142) (.w4 9925826243008742 134337959178608402 245806572670357230 296467464281329642)) (.seq (.w4 139967643513196050 124345803875623942 220609927891586446 237779867094555886) (.w4 38351367214138074 127693134780105958 279156718973420390 119139470284099142))) (.seq (.seq (.w4 66078275951987818 145738129651994190 71341837719378 264238343208377706) (.w4 152351524713471866 9930542180273830 139967643513192746 124345803875623942)) (.seq (.w4 237782719057036238 25685092231220758 143345502042787246 134334311912803374) (.seq (.w4 128110408099106546 212305419728787098 168677395426774582 83812483698467274) (.w4 111960084399851350 139967639170258082 220609927883596806 109989695194864230))))) (.seq (.seq (.seq (.w4 307411007755590894 19351406818952730 128709580738200090 126882166640024166) (.w4 169910481523776750 66501738252932290 7111149592317202 128567627750774298)) (.seq (.w4 239892196481107778 142078370722677686 143345480664944586 135745471591686802) (.w4 12459375978942234 2893203798691198 34270748814413402 124342346408988222))) (.seq (.seq (.w4 44122755506179666 127156821206434166 128533659856476774 100278516442269514) (.w4 169908394278328934 124344845966972098 7108194666187527 108125736305495846)) (.seq (.w4 304350524535147722 66500479834983438 128005910466989314 134903636539150114) (.seq (.w4 139967639246935578 28648031235679238 280141318591677366 134619447155036134) (.w4 169272712054250858 0 0 0))))))))
def a13 : List (Nat × Nat) := [(508,4219196810576987100587280238231692),(309,6511161098640450919455543083663425),(117,10750484250417857104507910836428823),(1956,160186471470530707941752861),(1201,710561760374226600356646489925678396579847),(383,707800413112599106090053629001944011232332107847541943051822537785748171924938756),(2004,44199812557293148773790547331321520132),(1851,1144027018716930113),(1627,77077322967623613738639507),(434,86070129467416830878847490271784042507),(2106,156563457705965448284053569),(1882,264925126152090325454925299506234879454165916790693895),(956,10478133472822848364570),(1198,5776176155414233882077917967399227433412845575),(712,7711662370695232364609),(705,1361810516479885554204615532684),(968,11363649248705133125657),(1202,290071143393668975842884978991369909141551402705587545022109379922766601956867148103553024868785380712452)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44122755253736137 34273458932744566 124342354998922814 65376495504000066) (.w4 128987911799638886 263360191078277354 175573725427598894 169240723284893926)) (.seq (.w4 123222991942788102 311385646636011462 22873786787896682 220609927891584066) (.w4 124342354808734418 44122755506179666 169279270585041270 15553165353748009))) (.seq (.seq (.w4 324474172995605374 220609927883591122 143345472086937110 260582716157004854) (.w4 31879048140528290 493730174403614 219625998367138814 132372157057012426)) (.seq (.w4 143200482695122674 324474069832241098 34273373241544146 260579331808366142) (.w4 22870243461104082 128987460749427778 237779867102945514 224378827253550618)))) (.seq (.seq (.seq (.w4 210481523223760634 175711130258968242 40322336352049766 38351367158039478) (.w4 16403998502886498 257339354422875011 52996226500985754 28643873603783714)) (.seq (.w4 129978326963521010 279860329100938866 65662167664496302 304353616870444290) (.w4 206817572415932230 312090944818712030 151511695270940334 175711074196201242))) (.seq (.seq (.w4 137856246298778982 124348891849625482 220609927891586446 13160185693274578) (.w4 50878043043070602 127157096246740582 250586994872523366 266351368336122210)) (.seq (.w4 112100328007732550 66367262854286606 20903320496704558 206820720707308930) (.seq (.w4 179659991677996510 132232394569618614 151511695256522342 143482189362823450) (.w4 138000909387109250 260579185797434834 47218125287654522 38641488022275686)))))) (.seq (.seq (.seq (.seq (.w4 19773821159538690 641721836175374 25411202066613298 34273458932753414) (.w4 124342354998922814 166003772732578406 106049582439141154 102530513814231546)) (.seq (.w4 102671650717370210 127588164755721798 307444846618938414 172900795483234534) (.w4 142506209832145074 19777562173836898 24278893932256914 37788017771347986))) (.seq (.seq (.w4 264942992640508974 324474542273004242 34273373241544146 260579331808366142) (.w4 28640862830264786 38351663529001334 28682519875751506 108588260307047745)) (.seq (.w4 117165988489399274 108618428111588626 128535004268664733 237779862895797002) (.w4 108301124481359211 186973268889115014 66361434563614546 127585634931773914)))) (.seq (.seq (.seq (.w4 100137903601421158 138706696936951366 264945054309617038 228775279284519666) (.w4 28643980978496146 128993228977934158 127157104575848682 264977301047286374)) (.seq (.w4 26537101892068105 311388674653621834 239891260245479002 127156821335412174) (.w4 127869055639552730 12288849769333550 122098320550986026 228773642784775531))) (.seq (.seq (.w4 137997314372736926 159146171425164750 16396963500334441 15271763427101471) (.w4 134760236199645166 132363983734118134 127584247657340078 124486232116235110)) (.seq (.w4 34273304414460578 47218597734063342 264801795794079314 220609927883588050) (.seq (.w4 100139577395616358 128283266576226978 16403869746796670 212728640416219866) (.w4 100135515410995558 311389495040869694 296467455584702002 22871012277421554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 239891260245475702 16403869730803262 296499487645568542 53129744179863809) (.w4 70392416634606 13721924568551182 65240894809768306 34277878677701938)) (.seq (.w4 128144397461658747 121386115925870866 179510848947036618 310681418009216854) (.w4 104219771759563982 9929820626683078 212728057399938642 128708330886731798))) (.seq (.seq (.w4 26529817685465446 123364480958137058 124492210627743566 220609927975475874) (.w4 6403596537634030 212426971087274 127157104798671082 127832897392024166)) (.seq (.w4 127586730352516206 324471591676088602 34273373241544146 16403869730803262) (.w4 25692393473245366 224690460451999262 296463525697756510 154003310040518214)))) (.seq (.seq (.seq (.w4 138000922263750190 30754059755226671 127582246378742450 127861707121300466) (.w4 6411508075531730 31880973248430774 220609927891584030 128989041465560522)) (.seq (.w4 25688472143075410 296463525697758214 117448742481271398 228774836961217298) (.w4 122095253850361218 115197467580105170 6131587667236355 255235318738654294))) (.seq (.seq (.w4 107178007795406338 9927247883339322 268604486704241110 43001987929279334) (.w4 124205040513780626 122094004061938694 260582192170599374 7811126025978322)) (.seq (.w4 127157104798663082 100279336789678694 212246792706290 53692976419021034) (.seq (.w4 496728126461190 160089303330135214 49189248987759006 127585514672689950) (.w4 324474486525728670 122093565975268818 260582192170599374 38773635461874130)))))) (.seq (.seq (.seq (.seq (.w4 137996987859278946 128706423938419746 264522966319171402 237785033925133350) (.w4 128146909957621111 312513311731029154 179655297386744734 127156821208670894)) (.seq (.w4 127016178099618522 65235762292001570 42997306414664758 212246792706290) (.w4 127867329185259754 186233942925575542 153760548730244922 256079670470050382))) (.seq (.seq (.w4 49191654251371606 264522966319171402 324474490747034722 122093565975268818) (.w4 260579331808366142 25691848090517970 212787747029686 166567659208548586)) (.seq (.w4 137996867628113002 9922440731269734 315573477135552042 128567623384893258) (.seq (.w4 137997314466191382 158689470368389794 14996344450518986 127156821368832006) (.w4 25691848177552958 55668532688167942 143347752701067986 255653592657367014))))) (.seq (.seq (.seq (.w4 24419094579578398 16404964742201526 239890848102419998 237782719057035994) (.w4 264903639136931350 161359556971795762 283515784120701342 211559374193890)) (.seq (.w4 36663251770212354 34273373320318410 25691848177552958 142359914414148998) (.w4 143204743176589258 264940673443202263 161359557186360626 14848546167394718))) (.seq (.seq (.w4 34273373241549830 25691848177552958 129267883531508974 142500660609617870) (.w4 44121604182314982 86209135682817703 128569079473049170 136030868032264414)) (.seq (.w4 190918943638359846 124346495281994086 239887549358869894 142500660609617498) (.seq (.w4 62135715059011558 19352957320626550 37226197423558222 128283266583298050) (.w4 324474069735774334 19393845487273174 4165073178169 0))))))))
def a14 : List (Nat × Nat) := [(771,153845034850356251810177171),(1511,5172640919436472867687714054750346),(1882,56165643266426495330394989972483710988),(1822,16372226258001241320536046758559893885025715438158650345095174),(1127,47523957722464955516108891457704869902),(116,923347884639912001),(309,4158389189197053119100005191516167),(937,86077938393225447550741578245510266887),(137,86073638522389474393105185923913744391),(969,60453006257643021016703001)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76775218455186977 158685248554869754 19352162711175606 131941397515273246) (.w4 34276899488468426 260576243726880318 127864348367847890 271697643771763302)) (.seq (.w4 161363890766284942 211563669295518 124492210537959078 220609927883594402) (.w4 142219576357756142 43600693484392402 210903413607829069 216671082191719970))) (.seq (.seq (.w4 69175669055101302 14989682971446674 128283266576360454 142359033954506878) (.w4 25266276957491146 260578816222103438 25547781986130594 127861337486596454)) (.seq (.w4 99013338362649190 111962390797291578 119979084805508574 280141894033673106) (.w4 44127028864425322 236509355627053430 228772715171613738 25263145835236910)))) (.seq (.seq (.seq (.w4 124345369979585750 220609927891586446 121816248327412326 129274703841397542) (.w4 197772686010814050 128711109905417222 54537084666714686 43137773251792466)) (.seq (.w4 176418584276173858 297030508590727182 9930069878047154 104223100305215902) (.w4 124492210613063238 220609927891586510 121812168108481126 142359914414148390))) (.seq (.seq (.w4 123220045612650442 260582780502215750 190882209750648550 9931297987166950) (.w4 124492210613063210 128283266574126542 129271100570015870 69316973379522510)) (.seq (.w4 3736864228443350 25685938367431030 304949943014330342 136202434624168953) (.seq (.w4 96620007417776289 49613402926289058 174025239504815942 190914339580740798) (.w4 176415895783017854 128713742454032782 229054082942050778 3731439681733862)))))) (.seq (.seq (.seq (.seq (.w4 34273304414457290 129552803052064134 43145104773942342 324478897255154938) (.w4 143344931034959846 43562408145649946 25691912639283666 142222488535764542)) (.seq (.w4 62276795057934286 43562408174620250 128283004690834438 16403869746796670) (.w4 127544679320588238 237779721065012842 16403869549271714 171912557905218967))) (.seq (.seq (.w4 126740527153350354 288023373885541862 181203641834472802 71401740633314) (.w4 273246560416628754 130256924318568206 144048635530645130 324475122148514742)) (.seq (.w4 34273304414457298 100419915478404630 122372575640748498 220609927978483994) (.w4 14988695005108838 49892927868437582 199496341339414103 16398981981610742)))) (.seq (.seq (.seq (.w4 144330028823026338 310403022623773559 65240916271107806 42721041210478150) (.w4 36809529849876042 154881608123487094 129412117131101102 137997314485322130)) (.seq (.w4 124345370162695626 100419915478401998 9925727626527186 25691848177552958) (.w4 128814714036882862 127019240439617086 124492210613066302 237782719057036238))) (.seq (.seq (.w4 16398982095241946 144330028823026338 95494249337363007 175292473908462502) (.w4 128711109814199030 14429408934959678 634154100265266 144331424662228750)) (.seq (.w4 38774498790809174 4996419221259302 124345370162695626 122372575510856654) (.seq (.w4 220609927978483994 110553057370905190 239887549329906926 231024102720701195) (.w4 139262912366977482 66219004894186386 71285709171530202 176984373139542542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264804505803627606 211507833275458 139967639154393866 128283004581121486) (.w4 16398982095247486 127582267708742306 124911784804325990 39061879434713562)) (.seq (.w4 219339390754030782 104222748118811058 121816248419946562 228769090132052774) (.w4 37232854614479782 184999430636897482 239890848102422306 43566333750218510))) (.seq (.seq (.w4 226799632979004822 237782719057035638 31041151558714074 128708330987520870) (.w4 138563056155562558 128283266762608074 260576243742873726 122378566990237062)) (.seq (.w4 127269101216794510 128989840346778766 128567571881463230 219344334345280518) (.w4 128283266762608074 100416981994510462 252451604434846162 66079195093474137)))) (.seq (.seq (.seq (.w4 165862568252213946 128572781736004279 96479424587304262 146585797265787946) (.w4 71504965605962 185006409943289358 135605970971072350 226802502139057954)) (.seq (.w4 22870672969637222 324474069742977398 260576505630232018 239887549358869894) (.w4 127578836103267542 127860792207806014 213399855885910794 127300964637937026))) (.seq (.seq (.w4 127724774712219198 36810363131072078 138278797937806670 128283266762608074) (.w4 43566204801849470 37366260579634582 124483612092728714 16398981968366982)) (.seq (.w4 212427156429474 141800498169616422 210053259111238858 96478964975863642) (.seq (.w4 128564999289640990 324474069840367438 128283266574126950 122374310608050302) (.w4 239895001136038666 128707072460392334 245065781969754726 99018111083024318)))))) (.seq (.seq (.seq (.seq (.w4 66219004836383354 96478965018202170 217231974890541834 137854446562773402) (.w4 124351473124708234 220609927891586446 16398981966004954 237779914426352394)) (.seq (.w4 168082376047533294 124492210645177494 14992277007833762 217509794731721398) (.w4 220609927878214346 185464081652977202 182325826386985613 25127300484897070))) (.seq (.seq (.w4 25691324105556942 237776822066548266 127586236420232343 37373059531083314) (.w4 185428622580056070 128707776892540959 104220033784022206 68053205038207038)) (.seq (.w4 212246719043942 324471114893432870 237782719057035994 16398981966011630) (.seq (.w4 77723114503084706 71848869430626158 230748480628690310 99434211756281966) (.w4 145877587176262330 124345842437001282 86486530289765158 128570642890133571))))) (.seq (.seq (.seq (.w4 127019244820303394 165865566097575506 229337456089831838 34273373134070790) (.w4 100419915441180222 109567491264941610 237779914460301722 260575960167547658)) (.seq (.w4 124208154269257102 132082766566824311 24282862751130190 43565573533672454) (.w4 220609927868910998 187430910385003110 304318721334124813 111818878759931082))) (.seq (.seq (.w4 139967639251914054 109989411814319110 128708902094965802 16399651892959846) (.w4 239887832846900462 119981652056575434 245098852260979222 94367507548414410)) (.seq (.w4 111817955341961550 139967695052803182 109988423859899854 297697853173468202) (.seq (.w4 119982632450066190 115197570644251242 146444355396243514 124204761323605034) (.w4 34273304414462982 109600103093702206 0 0))))))))
def a15 : List (Nat × Nat) := [(967,77076658875813267191783569),(309,7564065870964857241607),(869,923347884639264801),(1941,1287519605684460014683705163798),(1679,53174758938020651963137930531168591895),(1793,53173623033944513408824743034158940191),(194,7564065878117924888641),(554,6222212837954627566207001320504647311007252512),(1629,507615868781271743235640655937),(2115,702363576479833048102165820682230942638096),(778,7040482317504877494163209914746675241502064440377622805559202763583512592)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100419915337768173 127582267891581394 123222652549929574 13165876695043115) (.w4 37365805306028262 146476301471122466 219347078722686533 324473623059042370)) (.seq (.w4 128283004690828754 127582267910854782 113086455719762534 128849094268488594) (.w4 127017578314141266 100424150107626394 218780203295506898 237782719057036238))) (.seq (.seq (.w4 124210735634645722 78890790451452827 138560277210532506 104084741125151334) (.w4 78041095604083162 127304052643923818 95496972210081334 248613587100569134)) (.seq (.w4 139967695128169918 124345803954392522 220609927891586446 100419915478401754) (.w4 68047411109760406 127862123655793022 239887549486795818 272125014583253350)))) (.seq (.seq (.seq (.w4 37234082953891498 124492210599434614 128283266576226978 16399634711517310) (.w4 109606575522778518 226802502066183253 13159653129133414 293232915940807591)) (.seq (.w4 293263083759148826 496719446085297 293230648148168686 218537923976174182) (.w4 237779910089710469 26108408312798087 104217418164801098 273242265516969446))) (.seq (.seq (.w4 288026505081196082 135886458220511242 133916369718673786 33286265179936834) (.w4 20336642424373250 124492210625780822 121816248421647310 9929313716079398)) (.seq (.w4 38774318378451166 212843593270478 43562146135872422 25691324105559446) (.seq (.w4 182152560058240462 174977443441086462 279681182569136694 128704667200985822) (.w4 77623938256145954 128567511816539906 273249451041685914 182193227826925106)))))) (.seq (.seq (.seq (.seq (.w4 71195556381922 129834364045820274 14989682917183070 176977398053929182) (.w4 127578836014795818 239890848102420322 128283266574126542 121809080224520318)) (.seq (.w4 27412360371831250 36803620109621605 124492210613060638 25691324105556942) (.w4 128567851112533398 95635033933809806 76776184809595898 16403238407839338))) (.seq (.seq (.w4 287993976004477706 143486011999067698 264805987640086194 33285595020985410) (.w4 70375187225686 37226206019002650 127863931742004218 273949676536268934)) (.seq (.w4 16399651908027146 128283266703101462 237779781203859582 228878136338615762) (.seq (.w4 127441680547119178 100846835056183430 129130573411060790 279865302541998738) (.w4 144049185300225110 128426976188895206 50877003841342926 37225067876519314))))) (.seq (.seq (.seq (.w4 69173624430855766 137014697700203170 143349797247061822 264938641806400598) (.w4 13159975338577570 131520529601201574 282251010993856391 315044451904167827)) (.seq (.w4 127440130083592130 25685199627164006 129130466162838994 50877738059374482) (.w4 124345490242080414 298264655853462534 65240508388148394 217795199687263698))) (.seq (.seq (.w4 140395082968927438 96900765155397658 75789458970838882 138422052278179722) (.w4 239890847930322778 37647293281273574 37225068082302550 128426971893794214)) (.seq (.w4 220648454018502094 42158692479082101 115338307230076578 25694030045187646) (.seq (.w4 166572234318483450 124486515650661874 123219401356941986 50314831078165990) (.w4 284364035889627154 131661473021755394 278171526539447962 128424107028447422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 298335547416972750 66085667602764137 212023931823137706 137997331561123390) (.w4 109990141974744922 155558062433831730 260576505633113990 128707789711808582)) (.seq (.w4 123357175218903398 69175668950637158 211993795156449954 109990262130677694) (.w4 132930485523125050 298300410316131798 127163053332963678 50322330188717794))) (.seq (.seq (.w4 24278395716044374 37788017771347986 137997331467404334 124492210627481434) (.w4 131663934126103202 50883858503503426 76493085353151918 225957192326647238)) (.seq (.w4 128709099643673530 126596890704154194 145034266268078374 96900765158935322) (.w4 76070633300101198 138137759880906858 139967695053197150 131663942816703494)))) (.seq (.seq (.seq (.w4 62142857571929666 103410690056324162 67771236114570981 34132730232113278) (.w4 137997310086284238 69176205821549158 30755025189051042 148410599972474426)) (.seq (.w4 109989424692922462 37088204450762314 104641477504861202 237780249460150110) (.w4 122234303542398410 103414190405258726 130824036024648965 45532917785104658))) (.seq (.seq (.w4 279829805708805542 142501128866300502 282257526435811418 60033078511502758) (.w4 776016897315386 173186028812829382 49760363785948866 64818218619437058)) (.seq (.w4 139966586943119190 131663934126105606 44128459062447682 279824467155158438) (.seq (.w4 298330217386935978 83530493325805897 228773015845800478 318561351528385055) (.w4 80719132380175042 80997188464216506 83811736325261150 233838414365396426)))))) (.seq (.seq (.seq (.seq (.w4 140810694148821022 237779897275584426 81033811674600978 7254103387341645) (.w4 214558190102315358 91271149683280126 138419535381596714 131523205407117154)) (.seq (.w4 27233105583214146 92964431946261362 116708979432951358 103656735933798610) (.w4 141091748056861002 128995651428747858 128283601585774394 144756295836965186))) (.seq (.seq (.w4 324474550878277610 131523205328343070 50885215712118030 237779781299539614) (.w4 92958994521954627 149782289196453318 318982576279722930 122940297193130186)) (.seq (.w4 51440932957130302 158544734437053230 227510690602487282 24700621088035522) (.seq (.w4 63967136225624074 173185809771208990 132508402007215814 71736737604390) (.w4 282251010991660946 137997331561123414 239890848102420362 124345490242211482))))) (.seq (.seq (.seq (.w4 44121604189390566 122232087084467470 25266143904075238 25547781907487078) (.w4 164989183548656506 75334777678530694 128145140401248190 36808357234150990)) (.seq (.w4 237780249460150110 122234303542398410 75407430260558750 98308174449416237) (.w4 127021594214336342 218640724127713374 316592173606177846 127726252271668018))) (.seq (.seq (.w4 123357179513471702 237780249395792762 103413602046122658 29070827621784613) (.w4 33428943827567530 117554731400758022 320254139871071426 200068237563465158)) (.seq (.w4 127019395067612754 137012246455065442 188806605711540910 308571339242934266) (.seq (.w4 239329182061633410 57355218876829170 38641118814864798 282530578756862642) (.w4 6974294596845590 25411605922382002 16620654 0))))))))
def a16 : List (Nat × Nat) := [(678,42373767250265458825562029720566087734),(1257,86069054368486193176055704729038331910),(2083,85405880466247178430742677935899148292),(1294,10551929457416452956186),(141,10425371485540425789716117491933229),(883,112713364824129),(2017,705150469126520357656025066827580757508125),(2020,10426035036211857205618081654095919),(1976,673488346445956425234942001169),(1851,5172509673007115435713373221036079),(1567,10507082992648944201170535676502048),(1977,47319483217860287578903814933398024026284878061572),(2119,63477817400641655891656157900814639166),(647,41543161982467061369853605513286598700),(1172,990424876883542731748717764750),(535,29232876419697636715074959145884201974916828102681),(734,10506783398767504757229092763721760),(871,26014271405748623828686733685014044330844896909404632219123718),(126,159468297439219770604046236102087168375323233624775460224682219435355278506589733081989201324264737188595625231523844)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 103375565739196921 138419526834526334 124492210626432850 131663934126103202) (.w4 11336624275656258 220644957726770598 76634704394525365 34132730139187558)) (.seq (.w4 237780249363284946 127409954769538510 128990712031414402 240594651508181650) (.w4 213854343863799646 128707501957516626 139685752019688038 248334925413391031))) (.seq (.seq (.w4 52150693571398210 131104733675720246 31455767126810614 127441680718306514) (.w4 128990712069949578 138278806711503506 17381481513946778 2325353389949578)) (.seq (.w4 138000922296786006 119985235145330338 239890976742902838 128848948143132110) (.w4 240591855216952202 324474069917306438 236270315042177746 127299976676314681)))) (.seq (.seq (.seq (.w4 127440134531780986 236231789086446682 37088105635057230 138278806537831442) (.w4 104360577796345290 256080753030012766 324474159929823058 213854532836069026)) (.seq (.w4 128707501957516626 240594999214283426 236270315129212486 64959153436560953) (.w4 128987791667694238 127440134525620602 137856151733470122 131669822532292446))) (.seq (.seq (.w4 57633897711338422 282537828742270354 237779781299539610 233976291405105731) (.w4 205688210806480902 122093707543256430 92398076154291202 66219017739897814)) (.seq (.w4 137014217817918582 134052507174375110 21048627812180546 6689723065635454) (.seq (.w4 493322127090014 236229010258329602 119982065539029686 139967695053328206) (.w4 62135659213557202 122232267437965634 2326182467931566 138000922296786006)))))) (.seq (.seq (.seq (.seq (.w4 127160343268098770 128707501970886210 237782719057304226 76916144998357563) (.w4 128845542111776290 127017552606989758 290979338012787742 70684430107682)) (.seq (.w4 137856585616916526 13159013258956634 131527805112094126 256080753030004802) (.w4 131810559915528018 239890976742903326 129135259328384582 128426976113531450))) (.seq (.seq (.w4 281865730909212110 21040630361956341 131522909014658702 255227506011606686) (.w4 25407328102064218 128426838749946886 74071705214193102 64391337355975118)) (.seq (.w4 92817509623336474 20064264206352386 139686181421646422 131667241244102090) (.w4 256080753030008238 324474159929823058 127441590428962466 176700294546561638)))) (.seq (.seq (.seq (.w4 633342356424482 24984995265580806 1619209299362498 138419526837411918) (.w4 11329426018078162 2326182467931566 138000922296786006 127160343268098770)) (.seq (.w4 128426976113532758 287281595548896718 282108632831297198 256075620308163686) (.w4 255827122351443794 281830709595800665 255797117566782866 282530578960289366))) (.seq (.seq (.w4 138000922296786006 131523200928383698 237779781299539618 21048940269249542) (.w4 138419526986044982 11364898052181658 128989050062702649 138419535426160422)) (.seq (.w4 237779875785019266 220325476471576119 75651204000058938 225395668245220730) (.seq (.w4 28358640416656950 175430393778998718 138560277220102874 122237829524295114) (.w4 256080753030004802 131810559915528018 129130440289226270 279826494289812070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 60028664287272350 11335473266757386 1904163131951234 282255765377584530) (.w4 129134451788547494 255236057281403450 25407328102064218 131804671614324254)) (.seq (.w4 237785888739233346 260827899876412870 10352973679365646 87609135915534174) (.w4 141239804298595750 319266666896363434 34692866981957202 124066244344611810))) (.seq (.seq (.w4 129135259361156938 145174926278859322 50876660145134242 282537240354295214) (.w4 291404758565064346 324471054773329006 124345490238017186 54122224220478054)) (.seq (.w4 71109905944850 236229165097615538 256072635575508054 124492210625908254) (.w4 128426976188897954 236266819041824206 153760200731074321 225676497978756526)))) (.seq (.seq (.seq (.w4 309276225063292454 21041841547447822 100699251320491854 131527805145651874) (.w4 147282522445775906 124345490242209190 309236188546538086 121533807078608078)) (.seq (.w4 102953357703056934 128989840236546894 65093083605963742 24285757426699802) (.w4 147282543921268318 13162874441507846 126033798912869798 140394069330038814))) (.seq (.seq (.w4 137717767778013718 104359199238590286 100699784010468754 76070641931324846) (.w4 128567919932936954 138281903302318206 228771620068033203 292526681426169254)) (.seq (.w4 115337977471370678 128291658915188238 279857700381332270 139686327455391514) (.seq (.w4 128426976188632970 103654738621564134 75789158369659438 125894113709984842) (.w4 66081222338223782 137997314381125202 124345301238220942 110834532417472430)))))) (.seq (.seq (.seq (.seq (.w4 138420536106092386 138281903302315590 127441607500665647 128989561157520638) (.w4 126602809264510722 124345490168022454 100699251330980454 309310116573420194)) (.seq (.w4 289011418219880213 48910166414924438 496393088603582 246224172335169554) (.w4 65093083399783102 143065882611486234 130960225374773010 255236057301847670))) (.seq (.seq (.w4 126033798932140846 145174518439284618 128426976188632738 123217524380860790) (.w4 110834347738991026 138420536106092386 125892636322762586 66081222338223782)) (.seq (.w4 137997314381125202 124345301238220942 239894258098046894 117206399980604998) (.w4 259595341952524313 127437875205832998 287887154627543414 131668461032115866)))) (.seq (.seq (.seq (.w4 50883858503503426 225851626417063411 128987873287148005 42575050929936658) (.w4 24982220591136790 300549598634640066 239890848102424338 128426976188632738)) (.seq (.w4 128567455903845838 300587347222400586 131527766408758709 210719967918624414) (.w4 127440435176211918 128989582632490758 282539679795577542 22873636580953754))) (.seq (.seq (.w4 128571016478133638 237779927328689098 52284593423688031 228772685036978270) (.w4 207380578265008542 124345490231728402 128707673877187374 46240791704869478)) (.seq (.w4 64393901404132314 43137339604799058 279856497778820778 143204769089789722) (.seq (.w4 217795204142275670 124492210606509642 128426976188632738 50877948533999334) (.w4 66501514935600574 66219992744659058 138278806568634474 117203427914878458))))))))
def a17 : List (Nat × Nat) := [(1567,1282566332857361394169765290016),(1709,42373706403029091014127367241282854959),(2067,20554597104043473348201917373865138875524855365660),(80,705089490650214568751135594249378120957963),(1421,4564037393662757139589321703563292),(1206,23203568821705735130842444157478461566202748985376),(1678,1282566332857361420008288542752),(1046,7180720748725569367229978571292683),(1604,1188498911164399764702305190045),(177,10506867569017957791811020691947562),(832,1000560806360952987950361340140609968885071784988187152647435897973654214775406622)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201045518711853589 77057986218364746 69176270244088726 128571016604355374) (.w4 103199340192012414 110976940666457566 228772715222861702 25122421273726510)) (.seq (.w4 140952170263020238 106189847467331490 66078421983890306 100699783966430802) (.w4 128566880550849926 137997310086289534 239894305379258242 161608554552823246))) (.seq (.seq (.w4 201051926755479446 124345782305623886 237779910126144914 137572777356794530) (.w4 127017196238742106 145035868194281830 131664183201565802 110127782586418918)) (.seq (.w4 128424390719245898 309453808988655054 154459713562025973 99578943758732862) (.w4 309413384706788074 259591729654333642 13162973225619026 76916922481314710)))) (.seq (.seq (.seq (.w4 128425296852615254 236230225817439694 69457878353513258 128571016589807154) (.w4 165303968210983526 280848639525585194 125611972975730678 321522366466431534)) (.seq (.w4 137996107459791838 131523205240131470 104358967194095262 128286139912224854) (.w4 110130759181736470 239891311772502826 235003677734014514 96760435787239449))) (.seq (.seq (.w4 309415042712536918 236230225770384926 124345833836710698 127863936020973494) (.w4 309453873514485886 295204421903522901 228772435899256402 192887000629977958)) (.seq (.w4 111825536032771614 131523205235018430 110128328146882114 125193316885270090) (.seq (.w4 2610676811602799 128994590591754822 131523205328342914 13160851508891294) (.w4 319126144058853170 318844660487758674 127271296151260646 157422674015099826)))))) (.seq (.seq (.seq (.seq (.w4 128291006079894990 138423233284345486 17385097876279130 318844660485784202) (.w4 308717428138770782 128424381918159726 265229505697877454 220609915091360418)) (.seq (.w4 249464990263908966 167972535371238946 128283816304644474 143204769072488210) (.w4 319403830763789398 319126135392117318 265229505876135462 138278806479899178))) (.seq (.seq (.w4 131523205328342882 13162749884436126 50877948533998062 237782719056645522) (.w4 85642164361727462 128995127336311142 128708352533537006 193450250393066086)) (.seq (.w4 178247686278027478 139967699299148694 110129204339609486 75789158369660822) (.w4 114210793292106098 265222122592472382 85926556763857815 119562429959050622)))) (.seq (.seq (.seq (.w4 145174930582212430 255198185449524282 295201548356493098 228774720821857874) (.w4 85078236330926998 66219017705294118 75789458980146618 318848873824068514)) (.seq (.w4 145456478576250790 247069086890003926 66079203676988142 110136527240233254) (.w4 131523205235019338 38354760300039838 237782719056644022 269867665493957282))) (.seq (.seq (.w4 139971783827721742 104642194620878734 320955615412292678 101545643565321794) (.w4 119277329987603822 180921844545292134 96902186827190566 66219992716611458)) (.seq (.w4 76070641921230954 287002615950155122 192606234521305178 124210641331232662) (.seq (.w4 131523205240136710 110550897043113702 128432752912304802 218217356222597678) (.w4 126034357220347246 96902186827190566 66219992716611458 76070641921230954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 239893781381979506 223670746002561638 120969774874563490 114212111920205718) (.w4 66219022028442854 320954155105193402 104641696536005282 139967695054638614)) (.seq (.w4 128430279031197582 237782719056645582 172896006755356015 26535899513554510) (.w4 276062478367657502 131667241244107782 65094934623358530 294888648350043734))) (.seq (.seq (.w4 274658161517203170 137994397994786426 124345490343005650 274545641948912230) (.w4 132935407586188201 124206474965877774 56789563022577150 167268573150090375)) (.seq (.w4 184828612339892966 237785193002108686 301707977206730394 284504618756413113) (.w4 274512351695806846 141234783548280874 99998411639164822 71145465480940270)))) (.seq (.seq (.seq (.w4 76070629004871522 76641142521268330 128569152465735206 129136066846990138) (.w4 128987508013600110 139686168536354638 131663934119289862 50878498384318018)) (.seq (.w4 220609915039452562 121000226215500390 124067687640534573 246222497343671642) (.w4 138419535421573998 100701472038260610 106189551032403942 137713984037521238))) (.seq (.seq (.w4 104361054649780150 12286938415962786 298294826829549258 70383835612758) (.w4 46374121286730798 324474069830542190 126037153302511990 280139944378961430)) (.seq (.w4 52006515635326950 50880620115861266 38358222039879234 6967667515630551) (.seq (.w4 127157611527734850 127869858974604190 126878537394100350 279858082645221430) (.w4 128424510877536234 322817784515071438 319123670047195485 207802610324016678)))))) (.seq (.seq (.seq (.seq (.w4 253823245060868238 26110684805931894 122944046700757746 125609795384313270) (.w4 143349681282942634 137715839396810726 13162969031577426 127861586612388450)) (.seq (.w4 290134204270188670 237779781299539614 259275470835615142 204988066817969630) (.w4 127447534675628790 83670608028306378 66079959550206530 236234009758731330))) (.seq (.seq (.w4 125189180704098446 127726252449274358 26529821885664798 137997310086286770) (.w4 124345490254794626 239889168581859942 63406832105199379 192600388833182794)) (.seq (.w4 64672747927962642 66078529331954763 138419526846584402 122093501455863626) (.seq (.w4 102143416988010626 38636226864423762 290132164285765394 131804457045528086) (.w4 13162749884436126 220609915039450534 120965041843411558 315042935890413227))))) (.seq (.seq (.seq (.w4 137855464439222870 69458380890640202 82409120425250354 124344528181989270) (.w4 101440270732300162 76640021529303685 137856095822616634 101545677767510094)) (.seq (.w4 79448908554766166 180920358477437422 96902186827190566 75789158353145730) (.w4 205267948258003738 95777712927083842 124345490418503098 140107655153913886))) (.seq (.seq (.w4 265222122592472382 127867329045531550 21189776447871590 255235348778386726) (.w4 131523205383520342 259344408277356190 166000874710044213 165162265255023998)) (.seq (.w4 127445709301422138 126597285936567318 154463037914945226 145035833773856982) (.seq (.w4 99997470953511406 103797477596530898 82404468844464878 66219017705293662) (.w4 76070938251562426 2597680384106 0 0))))))))
def a18 : List (Nat × Nat) := [(1567,156563273053877121164107808),(1678,4827728529177634934082014020370497),(1755,89733396518700022077008023584588177440),(272,156563273053877124318371872),(859,156565191699914974252507168),(725,626465669593554552657445806222),(426,156563273053877125325004832),(1842,5776105362889409097926545261095740376004927505),(604,1306383069915082409401336900820527708094231700678854725360430246417216093996456619092754628325485719851691293410463170592)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 110557391058176369 120965703165217694 127862127772896766 137715899534088318) (.w4 140108441132797778 128430279031202822 220642217645247950 131525945313140725)) (.seq (.w4 318946958989004446 128001370789972574 221310703428109054 33428948207608838) (.w4 237779875788685594 2608420647702438 137571520053189706 21462868676251290))) (.seq (.seq (.w4 320817927440728675 66359742356196234 139688204304189874 124348891955138442) (.w4 141234375400033810 3308127713264199 20480154479560154 126594025960836662)) (.seq (.w4 127579231157421122 320961581151361150 128286015359094322 2611431419779686) (.w4 279865281083674978 13162973225619106 92966878908089766 20516270859553150)))) (.seq (.seq (.seq (.w4 287042656766467157 123081695995822822 308568113686184518 21466300359050694) (.w4 137997314371953518 128426971893930658 127579879678610894 52044942785321086)) (.seq (.w4 34981166467457013 131663934216411290 284613149347610998 143208183333847638) (.w4 131801312973102874 20232360435584666 192466476144203985 87611111687785354))) (.seq (.seq (.w4 139685477004940986 141093199915716490 128291963977437102 221591791775581134) (.w4 208365740826365774 127582327917317794 175541596072384638 143202046077370654)) (.seq (.w4 2610011061296914 56794339101445846 208362631322599426 239890848102419886) (.seq (.w4 128426976188632738 127580085865876942 126037677288134782 5840607920038119) (.w4 299137623967601802 21470350426047218 127861595458440734 124492210625913062)))))) (.seq (.seq (.seq (.seq (.w4 124345490242345634 237779875874672170 633789010059495 150526532778918166) (.w4 156536859621789670 249601837578396526 15411195449644834 64105940978827410)) (.seq (.w4 280138277939250970 290132306046682566 324474490894618198 131523205328342482) (.w4 13162749884436126 220609906432214246 292074517058227750 127869742908247462))) (.seq (.seq (.w4 319266778644939738 282530587470532962 45532599850176334 134053804253192078) (.w4 221035207149159718 127444528185803126 145177975701573186 204430102360726178)) (.seq (.w4 139963739538136150 284223246949093026 128426971976633898 299174062565035470) (.seq (.w4 137858728562728857 196091193418649250 66220568235412006 128568920552442990) (.w4 110127460564010286 141098018766660462 9785170434527142 255231440476766282))))) (.seq (.seq (.seq (.w4 287882902693285362 137997314531467034 131663934126103202 44121604294643266) (.w4 127441663529258538 299179972494560842 26249558364196381 128567460396082166)) (.seq (.w4 200622713466722594 37225991246905706 361582858142210 15133181976444930) (.w4 182193365261549990 308567022685065126 143204794712530006 138142394221268998))) (.seq (.seq (.w4 324474069840367438 131663934126103202 13159185057779266 127444528185804006) (.w4 223571242323909222 239888094758506046 223603941090463182 162624283364755625)) (.seq (.w4 83811689085866962 111817955370403670 244956237844122754 3035272833862450) (.seq (.w4 21467245242289534 12743488155359442 299141472234179910 137856259212906058) (.w4 128430279011667794 220609906397089230 117447990887815782 85642165503069294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140815113566620998 111573399974121382 32864877173216953 83950244720215902) (.w4 237783380439797310 123079243697819558 6686776636114615 258324594287122506)) (.seq (.w4 85500629191953966 320955246012206514 324474069840366662 127579553371593378) (.w4 128427023423969406 296325640254328270 54122392697341623 130537952611994186))) (.seq (.seq (.w4 173459927288580498 274368852422233630 302655970861450274 131529085030829490) (.w4 296326507619749534 123079011762245310 128426980480194338 237782719056383438)) (.seq (.w4 80715146531735955 119419669622358882 115340893857974918 128565149598944830) (.w4 180218251710498882 75087043035994758 66504710502287914 81137835738466134)))) (.seq (.seq (.seq (.w4 66360279195912398 127862639037843766 137715856584410806 124205104947597138) (.w4 126740840744027406 132789529092361614 237779781299539666 141093633617104790)) (.seq (.w4 296325640147505070 119699598416185015 141093633614876502 65657412118415763) (.w4 49751455946449486 295619560294383630 86205635114636530 2326152261340702))) (.seq (.seq (.w4 279860870256460082 239896951035987638 50880620104847010 121535864453926442) (.w4 124345490243653330 112245621336545894 128708025943525218 49473103426034934)) (.seq (.w4 93100479334253898 222014906270944462 143349750002417666 127164109784813514) (.seq (.w4 60453732720902222 131523205328348166 127580085855915678 134061500830128254) (.w4 124345490243653330 50454858856897126 128573125388993218 127163302270540774)))))) (.seq (.seq (.seq (.seq (.w4 2326152142589558 83952199111744134 97047038825271274 137861786694913522) (.w4 239896951078850386 124345490242211490 237782719056381350 74981605901536654)) (.seq (.w4 65663468021419105 24700621105860590 15270019634496902 130537995617509586) (.w4 124492210618040626 121530912273668770 124345490243653330 237779880083916106))) (.seq (.seq (.w4 6266582910406271 128286122613742310 299281986525798234 173463298889682890) (.w4 139967355743575126 131663934126105606 122096503628300394 132789529092366566)) (.seq (.w4 237779781299539666 74944557353209766 232430217953906090 138419535419345774) (.seq (.w4 234648562230038402 115338273746782770 204706591852530106 34552094941060182) (.w4 47646621298655310 124064079687123050 124345490242340534 296330038284848682))))) (.seq (.seq (.seq (.w4 74947022680296830 120409775482898103 77482092826140958 93099809409404486) (.w4 74283607590278 203866869941338554 255231779624263774 138133941460078110)) (.seq (.w4 131663942895472478 296326507663655862 140952659898732258 129135319322267562) (.w4 131525915348108982 44128459062447682 123357364409368667 128847702663176246))) (.seq (.seq (.w4 120262750124445258 232429991452937566 102951729807165530 124205096357531478) (.w4 124345490242216966 228771645736032870 127868622020577371 75228111274837810)) (.seq (.w4 60450692145807450 74947014090362798 324473988231532246 131663934226763218) (.seq (.w4 50877948628504130 296330038284848682 203862596479782603 64105945287562482) (.w4 2131 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1567,19111727667709609517088),(152,1282553032717675489118535278621),(145,5132016666715166907173374191083564),(143,705090987005265488361235710197953114259468),(369,2832409719939507243037484411540306914206523396),(2022,10506652161404721866370404864589835),(1588,631425891973111403484981764157),(2105,156565228593401472404168736),(792,347130055922504453357440692272260485054576),(612,631425893043256764533616828561),(927,5172640914600658886253902713479308),(946,1282582352637104298751978373133),(532,7768554096570812664855609154322436)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 208370465136779549 128573404446527026 50880620105114630 220609906505097102) (.w4 237779781299539610 10774205778461926 60488156894269390 162628333329516521)) (.seq (.w4 162659420280654206 128003599881406521 128851258817446774 228776357388032634) (.w4 77479060402278926 249601816220205362 60451091553654562 5137388631426082))) (.seq (.seq (.w4 63402253537050626 138142948063512350 124205096357138270 131807978732463110) (.w4 134056183589965470 220609906505097102 237779781299539610 296325068898108646)) (.seq (.w4 196119723799906075 97045625783523254 238346029730045158 139686181421387606) (.w4 117906556869614242 222020425455967317 93101763419899570 131810560006491414)))) (.seq (.seq (.seq (.w4 127579553364643394 102956729199433854 204810071672293458 66221294085150878) (.w4 163050391170654786 137997314355431810 124345846732230530 237779914417573394)) (.seq (.w4 93668119407434230 255228189036288159 15278012591833102 258330426653478450) (.w4 93666903868640798 127017556834326886 131810560020383514 284223083665100446))) (.seq (.seq (.w4 131525915348110934 44128459062447682 228735556361848914 128708107501639838) (.w4 63973802284617266 128426976186402898 296324334584270286 223843797902460699)) (.seq (.w4 30334085020451666 492591955117142 282390236403007490 7671131685197474) (.seq (.w4 324480074285780410 131523205328342482 127578763090660930 122093638987749502) (.w4 296325923560296162 118011332566876375 122941641523664770 282530836710367058)))))) (.seq (.seq (.seq (.seq (.w4 7533357848796246 127158681054154274 130541113651169338 138419526846581614) (.w4 324474542287294290 124345490242080418 237782719056379958 63969253768891790)) (.seq (.w4 93668119407434230 123357144273101030 278029474603403574 66079843608233826) (.w4 319270966183792558 124351473124445390 145177700925640210 168500220422199970))) (.seq (.seq (.w4 97183661803901318 137997314331183406 150204609027313538 39513452206949474) (.w4 291828611724811349 128282553532620562 168959235336636474 6685784500018914)) (.seq (.w4 208363696212738062 324474550876704174 131663942816697810 50877991578177090) (.w4 296325640092454626 228775880579810634 74140728543874602 124624328183451209)))) (.seq (.seq (.seq (.w4 149818962673207470 200762965617610286 30329837153752638 353211714306274) (.w4 15129282260173718 137854214807822446 144752280115285730 45248655397556246)) (.seq (.w4 39485771336064862 131523205407116958 124345490162385206 128565149589374222) (.w4 295661535215160874 97042091204087833 83952478108714850 214563716669869586))) (.seq (.seq (.w4 127158929951759334 45250966104644782 39485771336064862 139686168536482102) (.w4 131523205407117194 233839402131328670 47648682949152798 128565098124873258)) (.seq (.w4 239890422811531726 63967449876865954 232470402853965378 234687735549987369) (.seq (.w4 127867101428780238 126737903089027130 296329763288712986 36803834632636475) (.w4 45250875663785750 10770564784923554 249602314436419422 60451091553654562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14848722032202434 70388076315734 300264949723889678 42011594163291518) (.w4 119701166008634950 127019227631783134 324474069842202450 131523205328342482)) (.seq (.w4 60729615763050050 126741364816678442 60765362778214114 308568964110425333) (.w4 125752341236747374 26955135530633826 110559091869944206 258327561973861918))) (.seq (.seq (.w4 210621530682360750 143348921076220482 10913930690240274 139686168536485314) (.w4 131523205328348166 237779781299539614 22870372287972278 20375507506365862)) (.seq (.w4 25130556052544597 234683513605527330 128566489533193950 117875620200253270) (.w4 137852990586292822 124345490242348038 126741364816678442 63969253768896742)))) (.seq (.seq (.seq (.w4 133245070447807914 230606915346177109 115338286580045990 60730487649668622) (.w4 131663942895470362 50877622210989634 64007629382290986 123920400036337637)) (.seq (.w4 102959181624547303 93101789289324374 51446121265827022 125612226601225742) (.w4 124345490168286634 195380672580622950 82263856078854670 128285062000084822))) (.seq (.seq (.w4 126741364739739470 26961023813197059 33151471844918958 34129165436655590) (.w4 131669822531898818 124345490168283214 247031313627159142 202314063118405078)) (.seq (.w4 204706488692704214 74663327155428582 138141006763984726 141234375307235166) (.seq (.w4 137997314476286530 128285061775949902 255236057335274754 131802004577914854) (.w4 17381777949527594 125611964337160246 131523200869539830 124350614237023810)))))) (.seq (.seq (.seq (.seq (.w4 24699989722040395 254524883709926282 239043300428939698 208362618408862102) (.w4 261283023409188402 239890848102419914 125612604390580454 20619637626965418)) (.seq (.w4 143208183587866286 287882554708795162 128426971893794586 237782719056383438) (.w4 33425211482636938 128708107741726795 129135259393134130 126595224161420726))) (.seq (.seq (.w4 20619878262048842 17381137825072590 127580111641969290 287882365965113470) (.w4 143208183587868318 131802004376592154 237779781299539610 182188670861346479)) (.seq (.w4 127827103486775302 64677489575925918 222718993143498546 128426976368332374) (.seq (.w4 144189952940510670 82685883801175743 87751849128560978 127166093990234554) (.w4 301248918114343058 126595224161422910 143208183458898950 308574199685910178))))) (.seq (.seq (.seq (.w4 137997314476281330 60770392153984462 204712424442110873 71286211676021646) (.w4 32301274421464602 85500556137138514 301252474390644658 124345490343006082)) (.seq (.w4 141234375400561254 274341743840922214 128708313643293870 91131288328669566) (.w4 138002300829370638 237779781299539618 228771645753855910 117730338645123443))) (.seq (.seq (.w4 125893611260678914 128568413673556846 138001596358925942 140952891820677794) (.w4 124345490242344738 132931841814403686 127019257704940922 128427221058782102)) (.seq (.w4 93665190238689894 25545505695371259 119560436096139862 82968664278245386) (.seq (.w4 192743918130761722 21046127995324294 37226919228935730 6685784510760738) (.w4 14847820054593538 93663076994843066 140952904643582310 56074818))))))))
def a20 : List (Nat × Nat) := [(532,10506917115938747555979004234702880),(429,5801160364109906269021753898549252),(1155,42041054620464362888464713742885822609),(837,5192923322693005654154982198501441),(1575,348491351847913920859759452632967872905281),(587,11155830421997674962591518645387308),(280,856720397590692278490861363231),(229,1062229934294490129896429912252),(454,156565228593396520843747360),(1529,777463219307073044024230404107),(1856,42540427933787781135849074407337254970),(530,86444025665420532799234059),(1369,91278068826986058459897867),(427,290071143193347870230976990441866208909668010862631741150270044521514862694324900981063976053750886555659)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144189390134385749 287882902694203362 137861412957265690 239896951078850386) (.w4 128426976188632738 50877948543831502 296365222656937514 197245847033677885)) (.seq (.w4 66501879964310194 82967307116808026 138419535370979738 122096752749121446) (.w4 154465382977931575 66079255177661198 112663771841628858 104219771778174062))) (.seq (.seq (.w4 124626888049757782 25411489806618922 50880804784381666 137859690732790338) (.w4 493334982233938 128714335217582514 21046986989180706 255231453342404146)) (.seq (.w4 131520529601204198 237779781299539618 70052409246912811 83006915313338677) (.w4 127438871597482557 208370894683836238 127582327917317794 231554343343691902)))) (.seq (.seq (.seq (.w4 82968505336922826 154602267824035274 33435055650570838 128992640557712010) (.w4 280142340938211558 125617625195676902 128426971893800950 124345782305757858)) (.seq (.w4 226341709040258634 84660722568332130 127158436293445462 123357201083866190) (.w4 20625109650576510 139685713144120294 255229026540397574 237779781299539618))) (.seq (.seq (.w4 231626042335104430 127437875171761361 127578934889352770 237785029750102142) (.w4 129128610720947411 91137292731091598 228771400885144142 324477535865870774)) (.seq (.w4 144189922787659782 125617625204461478 124345782305757858 10626326911422467) (.seq (.w4 126034821035753775 493133133840878 15551516145418674 74661699281814366) (.w4 255227759521897682 131802004577914854 128426971893800950 127587576367877582)))))) (.seq (.seq (.seq (.seq (.w4 237785888654563454 95074970289996291 140951375877312014 128289202181181358) (.w4 42296388049410662 85501904919396418 228771619868708274 143208183626927954)) (.seq (.w4 128286015359094434 35121903008979558 22874615828512846 137859690732790338) (.w4 776017101655890 33425477996183994 127869051344586554 24699981229528422))) (.seq (.seq (.w4 324472557897580558 44129751865171030 131523201078070946 220609906500636226) (.w4 85498553676307046 225538806677178958 255237337307349578 308570862499467238)) (.seq (.w4 137997314476281330 65098344831061454 127157611622203979 92816904113686910) (.seq (.w4 124345490421782886 301495416152854078 130816025887441638 127860637529214586) (.w4 18088695180756794 57071012422418734 492604837790398 308569221713428922))))) (.seq (.seq (.seq (.w4 143204760352791638 137997314513772534 131523205328348166 33428948207603358) (.w4 128992640557712614 287007709779402982 2745452641588578 65092688355331498)) (.seq (.w4 181343837962409315 69315822270748842 42011431031475742 124345490343006046) (.w4 287076273455831654 84801116541225041 66219103622203370 121526892230675998))) (.seq (.seq (.w4 81560207300173610 324474503682922854 122091182167497378 52426610846142014) (.w4 124345490395565650 172866699030372342 81566134347956978 35114005705195698)) (.seq (.w4 143349814429289926 192607041870041034 52426701040455230 62139614878573574) (.seq (.w4 46236356086533674 128432001298014198 220926398451355086 95070189979243905) (.w4 91130073071290698 139967213964036686 228773097452539790 288442305169364323))))))) (.seq (.seq (.seq (.seq (.seq (.w4 32864168539000406 128283270903300406 265083077381661702 128424549452678814) (.w4 158864696448454094 287076273421882721 320954911235053857 129130569138642986)) (.seq (.w4 127017548248975158 158831015227498390 361260491015006 15551954289229846) (.w4 142501081573826322 137997314385448906 131663934226768902 62136621279415874))) (.seq (.seq (.w4 220609906438505894 287882623663148626 15593933388320330 54677701839357473) (.w4 135886621445394414 10770509036982154 25975457582059687 65233808019754574)) (.seq (.w4 324474069933297178 124624117756399058 288407624123745322 248051698180490094) (.w4 324474069746779346 127580292041084574 52847998677489790 40747516788939478)))) (.seq (.seq (.seq (.w4 46236287176088662 320960885368102902 37548981481836098 14855259059193525) (.w4 37225974055633682 144893661836673890 30892786031627706 135179201787535366)) (.seq (.w4 144752735226234578 178635479952723990 106608881623435414 104225501135049846) (.w4 205551025315581046 144893120530548534 123639028129268574 22871738387997602))) (.seq (.seq (.w4 2748137025504006 241720439493034982 140390221182731398 131808446890450782) (.w4 220891415823843770 128994693476322734 51727759450644710 131667241244099854)) (.seq (.w4 50883858503503426 281272544314950791 265783990272329510 324474550878933158) (.seq (.w4 45529924077817298 296326718112728510 220891415823846830 10770431769254562) (.w4 128426980375600214 237782719056383438 284224285183025142 139967372861841210)))))) (.seq (.seq (.seq (.seq (.w4 46233611519599622 124345490242084702 192143203533134438 91832557712641238) (.w4 81982548594460510 51730443821452786 138560268629642690 131667241244102530)) (.seq (.w4 296326718275128874 255234176198320118 124345490242339258 59890837573573222) (.w4 33435055579663934 255227763973361234 124345490242339258 287885788983529002))) (.seq (.seq (.w4 111960256218301887 141093642255534506 128006756552745538 128564518192483666) (.w4 299842565457650594 34412143442075010 137856585473921442 324474542287294290)) (.seq (.w4 62136621286231506 296326718112728678 10773738733505966 128426980375600214) (.seq (.w4 287885264910880206 128706011714488706 308536607012755590 95071242437337902) (.w4 48204043728391750 239894305377423182 316908472050453966 66508266808874789))))) (.seq (.seq (.seq (.w4 317578083191949966 316871835981913914 158826037403650638 10767996472723842) (.w4 128704907932540766 140108441131227270 45532595547344546 287879943533039146)) (.seq (.w4 124345490395565650 96761448340101734 128707227054442326 25403896443637278) (.w4 92825803314236838 262827274749018814 291821027030925746 135461651586555666))) (.seq (.seq (.w4 324474542286638606 50876660145134242 208370637141642834 128426980566830642) (.w4 237782719056383438 81845310309371330 44129223663880782 143345545054329942)) (.seq (.w4 125611169997719390 138419527005311002 239891311785742162 208363404142513822) (.seq (.w4 237779781299539618 111677226486499891 124626402567326262 274371674300946306) (.w4 211776206673350054 0 0 0))))))))
def a21 : List (Nat × Nat) := [(2105,19111966381029848522784),(589,41875570494978437480025158175325036588),(1844,156563273040366322281873419),(75,777464127550977769636802846731),(2045,19111727661108714545184),(1368,41875428518109095670909036737760223276),(2039,41875570507364486817312898691376504876),(1029,212801179883425507634501755074947038827498840424125282975527270346643375149615902152161341359069478346756),(1569,156563273125940218263248928),(962,1282566333890424125785457041440),(652,705102951315009324159279087743955531849759),(1504,4128617943655095018059569995261476417804202164335995473321478728335065577654793150478)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45256016716699521 302664590857142274 127164315834326102 137856125879388470) (.w4 324474550877228894 45532595547347618 131807016586907362 140811991121333826)) (.seq (.w4 220891390037004198 127587576367882230 282572948712527998 279860685361185401) (.w4 143346490107699206 61721478452414262 35115616128277806 131529085043546470))) (.seq (.seq (.w4 22871738087575198 287879943381255590 131807016819822162 220609906500636226) (.w4 54115291944557158 36526061944512274 79171314320974 265080942942290910)) (.seq (.w4 126032020758135510 131523205407116746 57633554170056350 287879943533039146) (.w4 124345490395565650 261990622457600614 282533039766572574 208369172584009130)))) (.seq (.seq (.seq (.w4 91835005875064482 127587576367882230 135460968680724606 37267506595040818) (.w4 274232779361689361 262831389352333290 37232047160623818 131669822531899146)) (.seq (.w4 208370636913049654 128426980566830642 237782719056383438 255231809817182263) (.w4 59884799894422098 1903870987534646 131810560097586738 33428948207603358))) (.seq (.seq (.w4 128992640557712806 50920571989598438 66501570756023533 244953815482830370) (.w4 128567627923786806 308570883968011850 127017569723811638 59607658767257118)) (.seq (.w4 12463950112822962 21466519400284246 35259518993505366 46233817674095826) (.seq (.w4 127587576367882230 13160344636823678 139967643513194214 131663934126103202) (.w4 62178041944018498 13198484025185953 177681313230163513 105908196312813090)))))) (.seq (.seq (.seq (.seq (.w4 102530513896151930 66501630894476590 111819359796397910 139686241613974638) (.w4 128708094691053450 153723776389025350 320955739996226254 127302480620754154)) (.seq (.w4 105908196461971470 112100581403596502 96899785871395794 109989600722488006) (.w4 139685885033909586 239896951064432522 211851525164610 237779910142789350))) (.seq (.seq (.w4 106610634084092887 131663788007301714 203862398792302666 125045660220855538) (.w4 60448222395174658 122232404864860586 324474074126421666 29204030922791526)) (.seq (.w4 127867750148279746 124345490363060746 212246750108262 162520405289141990) (.w4 106651088179105341 233698230918252981 29206935205779790 302659870984831842)))) (.seq (.seq (.seq (.w4 33293420546294518 74300905685598 218776823119418954 131663710793433438) (.w4 2605058761097438 135184578951974438 129134434664910406 131804388080158042)) (.seq (.w4 309133829625810498 239890847812489198 211563816223822 200382255695333094) (.w4 127438863213336933 25407610465917542 128001568444290635 123927830350465630))) (.seq (.seq (.w4 200765929352923522 228776718016382138 24421972287497222 124345490122015950) (.w4 109990270695968338 259914277613407818 227927160672030005 180499730912975718)) (.seq (.w4 53695103703520926 33285964606538890 70383778202206 12320644129161598) (.seq (.w4 129136079581812946 188660074292514374 46376732720563894 131808446770381926) (.w4 135885839730282022 124482710163361806 182191935059335842 324472175631466922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117026432254117211 68613105495380414 96620591636745742 308571657098168154) (.w4 235809602476117122 125752620402283110 42580466871504466 139967643513196102)) (.seq (.w4 2604852611059154 86064051592957478 118715110208638010 127160248769644374) (.w4 139685752019688038 64814622503833002 164215366807129686 126735721084948501))) (.seq (.seq (.w4 164174152378163558 125187449780637198 131523454332505390 63685034211348126) (.w4 143486016206081426 182185862162877906 27096177964420482 23010976630637834)) (.seq (.w4 62558223743779978 12314948991125098 48208948579869550 14988944326983754) (.w4 131810559949733894 124345490238276902 80255972682308198 96618323801606410)))) (.seq (.seq (.seq (.w4 141230857795997230 128001877537394594 119564070830542370 14566564323197758) (.w4 59887926910193234 247775458598784598 124205109126303170 130959963128533022)) (.seq (.w4 12314927515632562 13166744086848366 324472175631466922 86064051592037670) (.w4 128714034561879006 127864219626835486 128426980406007586 139685752019688038))) (.seq (.seq (.w4 263673512062386567 139970027390438974 141093633564809830 137997314476286530) (.w4 128255084076666318 150667957522467410 129129843322069578 45250270153874758)) (.seq (.w4 189084232368326490 308571657077200594 228775330822559198 98308174403273094) (.seq (.w4 86070575631238998 139826901721353010 37366621479964546 135883254154200850) (.w4 38780498929586158 258327540492473402 13018219862626130 208365753785057630)))))) (.seq (.seq (.seq (.seq (.w4 13166744086840666 324472175631466922 128426847260315298 14532532094832078) (.w4 181200527848178494 66078834406919742 231871993607559342 127727033915737962)) (.seq (.w4 30470600502873654 129130423288660842 23011964717307978 70383807562226) (.w4 319122630667469182 208365848095559218 144612186703862958 13166744218042442))) (.seq (.seq (.w4 124205096357135654 131663942816697810 38774318471515714 122237765102536466) (.w4 62135607565292602 92965581851173894 85642135454813758 127863888842526282)) (.seq (.w4 220473159043062090 128572807399145886 223570289914479918 7815141947805206) (.w4 60869369619350566 70594271182858 319689141397554402 239890847933861654)))) (.seq (.seq (.seq (.w4 211563816223822 297034258099537638 324474009704793382 124345490238279330) (.w4 123361099778202214 111962558423043634 128572163234269018 161218720776914738)) (.seq (.w4 92966854441114282 128426972073364930 135883988502515150 239891479378202638) (.w4 33608331812343378 141092912113061117 66085667560295650 163049850120113262))) (.seq (.seq (.w4 128708309402585474 137997314476544486 324474555173506946 145177855461363150) (.w4 237779927328955042 191897586263825067 235809057198378094 128708107539123258)) (.seq (.w4 239891311785217870 111295425384353230 111223782048732609 126599351637444994) (.seq (.w4 128571574849182378 46658525520269006 128283266471890398 233837194595992506) (.w4 63685450930261838 44402692610400406 280139321338823034 1936978))))))))
def a22 : List (Nat × Nat) := [(441,2332974568006230048),(93,10551947471814962438151),(757,6369171847782813169540567212113946),(1588,77078355953739604167237693),(1426,58824464373559864367091499293271506955),(329,495223169244869701470437761050),(790,340321583710901033373321705305295350005825),(1392,111225861386506744732713025),(14,7892475923302639734427613300481622540993007015863046954832123572048893452044172615686)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143486016466911289 182185862162877906 2605539762831786 131520598336412758) (.w4 127441818244812178 2083134416293442 27796102781933101 37085000364396170)) (.seq (.w4 62804777528528330 154463334278565346 111260180880499614 98308174405114766) (.w4 110129200202450774 128708313716034346 22029181490758370 124908590515949126))) (.seq (.seq (.w4 165303415143341270 128985970567742434 23010985227395966 70448327626766) (.w4 293512410684653578 44404028384287830 182186094128603386 324474555173244754)) (.seq (.w4 131807978751725010 14992337233055386 63684896779076278 237779875727081478) (.w4 66220567095905682 197246379615524294 127863936022023518 140955915383014118)))) (.seq (.seq (.seq (.w4 91451439526252458 148551869973466657 123779593936899662 324474069746385938) (.w4 9222100210486938 62135607593206822 237779910252366638 234543759721660667)) (.seq (.w4 160938031844625346 110834197415269110 84092751770618650 117730488926406490) (.w4 141093633621169606 137997314540244910 81567108154231378 128850176402853426))) (.seq (.seq (.w4 120404591371816522 228771624330137114 127159393786333734 204285873979198998) (.w4 46936315302186566 124905944821337794 37365998695288266 142356272386082154)) (.seq (.w4 203299118141083590 324472175631466922 287460153511448486 128426980370226262) (.seq (.w4 237779875712401694 124345782305757858 81564351973330643 212246848545646) (.w4 140948897502529254 255236207720079938 10066649697812758 239894305367590182)))))) (.seq (.seq (.seq (.seq (.w4 228772582053711694 127860787847398711 120264111667217718 92965883552140638) (.w4 204280767262431590 203295609064852966 324472175631466922 46373301151010790)) (.seq (.w4 124345490242342438 120302689059412582 100701600940887581 124345490343004970) (.w4 25548442279058022 11937404406664754 94514958174981689 11902056623442190))) (.seq (.seq (.w4 24426967278751262 140950490816119846 255236207720079938 10066649697812758) (.w4 124345782305757858 9925908004801106 295380060151678246 197252057567399021)) (.seq (.w4 204284134672371274 143201882723651046 62135607565293202 125617625204204550) (.w4 131800956582698986 137859690625175106 228771624263290706 127439210906717758)))) (.seq (.seq (.seq (.w4 117449012926061158 119561283341847662 23718194652711730 122936685131006290) (.w4 127160261468949022 120264107397809490 24418149770791506 142501047033466430)) (.seq (.w4 62135607565293202 308571253350016006 9789044631604722 46373309622849186) (.w4 137859690837249574 9964158886285138 156289352592594893 158550043007327566))) (.seq (.seq (.w4 178808853742951506 126735184201851430 239890847915901210 26811236714483358) (.w4 287460694435365926 211563835883806 57491661284509414 142364587323360994)) (.seq (.w4 142219602234778630 127439210906590294 237779781299539618 64675109028335314) (.seq (.w4 26114782119530838 123078723992755390 258923389785146338 8659261921890893) (.w4 205831684247060682 66501935810415814 111960097284622170 179233127878037630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 127024969951811046 145174995008556934 9222100210486938 141093633617102078) (.w4 237779910148820910 212594628955670 307624286060349158 297452867212609285)) (.seq (.w4 42579212919440510 191058766387809822 204281896837521958 131804448282054214) (.w4 142076438021604558 137997314369856066 3308398313537746 71062622504398))) (.seq (.seq (.w4 142219245762584410 143209166886213266 212246591768146 237779781299537638) (.w4 52329063566609874 69317115016188081 98448911937770750 111960084399851350)) (.seq (.w4 129129723012518250 52291963460324894 3307702732131914 124486382284506082) (.w4 56929802280698550 211563835887074 287460153511446246 137997314476278046)))) (.seq (.seq (.seq (.w4 282389772553617778 143204408350674894 46373301151010762 124345490242342438) (.w4 150100410772331110 258890536643304038 150099140603746662 13021982475619890)) (.seq (.w4 282398319517434502 142219602380002962 10070519473180614 124492210540577046) (.w4 131663934126103202 14988738046660162 212843592221734 56970754877753062))) (.seq (.seq (.w4 64669810353573461 37085447140478510 124210572392073606 237779781299545094) (.w4 123358304771703846 77056848143616399 239889160099532358 219347615774836075)) (.seq (.w4 54293504125502634 86485164600138085 48767195544880662 127864597584743930) (.seq (.w4 142501081523751310 324474069844168650 124345490343005650 55099867027669174) (.w4 127582422344859654 55137675823482450 76774277868490325 125896209655203178)))))) (.seq (.seq (.seq (.seq (.w4 37091876704945022 127720338000517970 86485830240639334 124205096357400414) (.w4 212246569100294 255231199789909734 124345490242340382 239888786334746542)) (.seq (.w4 247388576583978546 147532413367818421 233560843526539858 20057645512462834) (.w4 66078275979382182 201045819488797350 77058991206108666 142219155481103254))) (.seq (.seq (.w4 247350063736098386 137997310086811470 2605166135283546 56932207492009510) (.w4 255231337253375982 324474074126421666 124483053742000526 62135607587445410)) (.seq (.w4 127269423375391334 128849076967381726 123779593934935330 119698365604240214) (.seq (.w4 140389954737215698 96761956117452726 76070629005134258 170928752773895762) (.w4 128565183915952270 126037106071244370 137715856584413014 124205061997662034))))) (.seq (.seq (.seq (.w4 2605166135283742 56932207492009510 324474181524197358 124483053742000526) (.w4 62135607587445410 55106515844664966 237779781299539618 130853864621906807)) (.seq (.w4 129130002282123385 76776292189669170 31878001157672482 246080630231469502) (.w4 100845391994880994 247350063612627358 139686177126942638 124348892035878346))) (.seq (.seq (.w4 127439691934008358 123363664943713834 30752075361983351 318844484312834978) (.w4 42154779745526638 124205044805607138 37365998580605958 2607408131276806)) (.seq (.w4 127441817993944150 247350016403246658 145739803484330598 101825795674015574) (.seq (.w4 127016556170779386 137997310086287190 123785941877460826 237779880083916938) (.w4 298759619651737663 0 0 0))))))))
def a23 : List (Nat × Nat) := [(84,747776236439479446423541915655),(1066,5517310632642305387358024254996488),(404,7379400271844157423647),(346,71938465680853084303786049),(391,60452821830775912253358087),(1757,60452821830775917622337568),(40,60452821830775914401112096),(1551,495222262550676144329041846302),(2122,4575346531314292072506)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 134057051176640809 223565879091860186 127863923153637650 36671854586823658) (.w4 324474069783484478 37366548558581202 62135607610639438 123358145976536614)) (.seq (.w4 128426980412431446 5703791961378254 42295542082804326 228768909808570650) (.w4 6413294591086130 123360297694199814 128426980412431446 237783535099776462))) (.seq (.seq (.w4 228769489702129379 128704843350736910 132930618682577442 4015599144206574) (.w4 127439691934007478 131802339562163634 247350016403246658 127298018261536482)) (.seq (.w4 128673830606672602 320391514438698798 134053576637222450 30752101250829870) (.w4 124206015470175110 237779781299545094 123358304771703846 178668266643296987)))) (.seq (.seq (.seq (.w4 76916965253777850 124624336636417722 129130951402262050 223571243569058930) (.w4 128992889665945714 34974324690587186 124069834855482346 104362029528056846)) (.seq (.w4 247350016292752966 123358090260840522 131807978918710730 37365998695157314) (.w4 127582422344859654 222542836236748370 143487085735774002 75934414198608390))) (.seq (.seq (.w4 158261330970347426 318987764501776826 319266933097959342 128992889755212278) (.w4 35255808164695602 137856156154921934 324474499337097054 131807978751725010)) (.seq (.w4 38773923334524482 127439691934008714 55105983091379754 66219657746875363) (.seq (.w4 110980926388244398 107737809594817070 179233097812215638 127300127000560510) (.w4 128989831733644874 137854334851942190 145174995008556882 127019360780229282)))))) (.seq (.seq (.seq (.seq (.w4 111013950317203022 145035198176499325 75929925889886418 66359742308616898) (.w4 88878427661207386 95634591605787098 30752101250174510 138419243453451810)) (.seq (.w4 138560277219708746 127582328021127042 129127618496105918 154430874034834514) (.w4 106896769098914350 179231207999212302 127160248596761394 218362702247298878))) (.seq (.seq (.w4 140108432541290034 124345490343006238 129130521892815030 34974397614328914) (.w4 124202729701835814 237777723941921798 213573448660060831 128003415071592474)) (.seq (.w4 320391205109172058 110975450289741170 36665893169991246 138560272828793886) (.w4 239896951064432514 212246662155842 237777724009416422 178248453924685342)))) (.seq (.seq (.seq (.w4 66219004848573546 217757052812200038 66079250910220582 228771864849093606) (.w4 127860783435812382 139685313739300210 128708309424741026 321486255532737270)) (.seq (.w4 25407830493824950 170933253900802606 75649400118381534 104359916536530774) (.w4 64389378875133510 26673681993764438 138278793653456410 145177975716253570))) (.seq (.seq (.w4 313886431055911586 213395565089327242 318844660465862790 30473551146059914) (.w4 138140757689959274 237779880028868442 52426596892777122 128993748805688402)) (.seq (.w4 319405153811367082 26532897217121862 239891268835934950 49895358902242970) (.seq (.w4 217795152380624902 56932207478899682 124351310021725782 156854999823061755) (.w4 111825536032771614 84655620089383618 128707794123819370 36810174106768122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 319129764714974666 62135607586131406 55099794193327110 170968120379903530) (.w4 78887268524297785 140812167174362402 96900228326430646 75648420834642358)) (.seq (.w4 123782518850521194 138143583693380434 324474069841940322 62135607586131406) (.w4 127580214706378798 127970778820052562 138137622273529122 204669961194639202))) (.seq (.seq (.w4 80854810309624794 213574174559899170 87471306164080666 75789446085936982) (.w4 124351473124708226 127439691934008358 25266276893923374 100840147839682478)) (.seq (.w4 25547781907746334 226559492873192418 202596079171340385 214275250605722718) (.w4 87751849128561778 140812162994866618 128007882044672174 34270654336142930)))) (.seq (.seq (.seq (.w4 137715856584412614 124346001349480274 100842303858871854 34312083779817034) (.w4 202596079171340385 214275250605722718 87751849128561778 137715856584411578)) (.seq (.w4 100840521511800658 153304849483763618 80857571929556842 127723576518711242) (.w4 127159398191925166 123785942001716810 127304026921801675 71427696435468138))) (.seq (.seq (.w4 109848931908912990 36809392580005914 69175553081672654 128708313816960558) (.w4 25544629401486030 137856310635728434 324474069841940306 212246662159010)) (.seq (.w4 34979912436877030 237777724009416222 75369960981958183 127721381752806638) (.seq (.w4 25403887714635294 75935968952648406 212246769764334 55099794193319654) (.w4 127445052106018346 214280778187180015 25269292028074342 127860787731038922)))))) (.seq (.seq (.seq (.seq (.w4 212246848540106 55099794193319654 127445052106018346 71426300507787290) (.w4 127972475240779214 36803783180618158 141236982611649442 87612048016218038)) (.seq (.w4 217795152389277534 56932207478899682 124205096357662550 237779781299545094) (.w4 56965394640077862 123779551046209077 55141167539490646 36806639516853129))) (.seq (.seq (.w4 124204598215252874 62135607586137094 145034291801164450 87471306296725378) (.w4 239895142838110042 237779781299544994 320257962429814831 141231751247103006)) (.seq (.w4 91693430883555254 95774173727361462 124205096527535474 124345490343011334) (.seq (.w4 62135607586134630 102106110926298483 87334867987273402 96761449339623350) (.w4 137713971152619350 239890233748295058 204742124055760722 127723151414464033))))) (.seq (.seq (.seq (.w4 246080308065936250 64675122963350550 141234783590616650 99998411639164822) (.w4 72834315341204206 66078271626872678 201045815026321526 318140277216846554)) (.seq (.w4 122232628449971798 139686168536354638 239896951064435302 62135607586131406) (.w4 123357526373402194 81282606191808026 73256102576326502 127726686038329538))) (.seq (.seq (.w4 77342227054530126 190351337917845046 138137622319793694 124205109242564486) (.w4 37373124065305606 237779927266689030 194962415814255442 111255005413706982)) (.seq (.w4 102956239557168406 128708369541043146 218780190305486630 140954403565667350) (.seq (.w4 140108441133453218 37373124232285642 237779927266689030 214101189517189970) (.w4 128708369558473514 60131114 0 0))))))))
def a24 : List (Nat × Nat) := [(1551,4056917728217859615657387308294174),(226,8417833883662119577474635769708656),(574,1079557466111284392732869992473),(404,900805697246601248),(391,1079557466111284392732869992503),(1454,557133469836173616568110424125),(493,7379485846839650426912),(997,593494655848457831640838378672615208747040),(458,24910494518524779922438441551149651780626157913755339935252545)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 218780190247159593 140108380907701270 239896951064435302 36839933805265958) (.w4 319548352180722425 73536460914886906 66642149335698414 97041468281653086)) (.seq (.w4 140395061485308994 239891311785217870 318144348894727630 77342664169326162) (.w4 64389215696357527 164876791669395006 127298009671866810 123788372865386646))) (.seq (.seq (.w4 73543126623127626 96625182885088238 125611577820776294 308569904689646290) (.w4 138138129182037942 324474507927031630 128426980584525266 63684896758238670)) (.seq (.w4 69457843949076486 56938023034752598 64389215778279319 238342872983602654) (.w4 324474129922329734 237779905957400018 145032943191920014 228773050192433070)))) (.seq (.seq (.seq (.w4 64389215696358915 126178075442482770 78189491017158206 127723177074559170) (.w4 127298018171618154 143485647099594902 107455316549239830 66642149468998770)) (.seq (.w4 97322947734079326 145033815111305926 138138129182171714 139686185716485966) (.w4 239891479276364806 14992337233055394 62135607610639438 237779927273508394))) (.seq (.seq (.w4 202419977983697746 78885825553959302 31455767216721466 67490882141883938) (.w4 145034291880986886 123782883879357130 242844947900565767 128850343906190298)) (.seq (.w4 139826472180451478 239891479381872526 72975065686287186 87470369901054426) (.seq (.w4 36806214136663207 112100684493690954 87611764475103074 239896951064432534) (.w4 129128541794272294 140422566617094758 26533541366140445 248050937983339954)))))) (.seq (.seq (.seq (.seq (.w4 324474069933295406 56930210267989030 124344536771922262 35120983818604418) (.w4 100562160437235282 140951160950688826 97182661080846242 129130440393035650)) (.seq (.w4 124061833595787878 74383358688333718 35117879738961490 124208090033888138) (.w4 62135607586137094 74418733034573198 128714141986658461 291542084885650022))) (.seq (.seq (.w4 193731949657001458 64388451337833998 324474555173506642 124345490343005650) (.w4 62135607610639438 116463078439849514 140387914655795042 237779927261848402)) (.seq (.w4 36522187947937007 120406421053835142 75085720036248430 324474069842986850) (.w4 129128541794272294 124061833595787878 126603061591904150 35115053614307686)))) (.seq (.seq (.seq (.w4 112803375517077486 66648098058607702 308569913274207730 225395397799642966) (.w4 113930903312210218 318140869884314406 138137785583996358 324474507927031630)) (.seq (.w4 128426980584525266 63684896758238670 127580270566244358 127125421882017718) (.w4 124908444487850098 166007742515189082 233837898959883378 87613022900522306))) (.seq (.seq (.w4 78183589859886034 145174934863551090 239890422651487626 149815990628585038) (.w4 62135607593206634 66079044781540206 30473572617230598 124345490250343330)) (.seq (.w4 45005040412203622 128989823047768589 44972609031570378 124066974436887082) (.seq (.w4 30473572616965986 124345490250343330 26114699355462246 115338299574257482) (.w4 145034283402859894 66502051797469898 87611764533036894 112804694146616174))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138559925015087714 62135607586131842 110551416788289106 30473572616968866) (.w4 30614301428878926 140395439336001058 228776043784638018 26142785388842515)) (.seq (.w4 25969947198429817 127580270731789318 128427242653026230 128986704913960398) (.w4 37367175613451794 237785888681295878 128566764653282311 119839077497767742))) (.seq (.seq (.w4 126738044625817162 37373124232288614 128846907961442310 128427242653025134) (.w4 45002184365116878 42018023711252085 313776298434825758 77339551399087686)) (.seq (.w4 112100375217901594 66359755193256274 231726948275915190 44968473018173818) (.w4 128004677820681762 30470609002759018 138560268629904830 211301776297858)))) (.seq (.seq (.seq (.w4 69457843944228582 237779781299544994 138176350095346758 67768981185434397) (.w4 128989831651855742 137994221937035082 56928509576547906 140392901046373930)) (.seq (.w4 37370018872495558 124210735578546182 100704345356797755 100736652117347218) (.w4 289712455590543605 7675817585872878 239890848102420002 58196134726533382))) (.seq (.seq (.w4 69457843949076486 140395439422508566 138141101283806786 71004083723734983) (.w4 142076532528587514 100701596409992438 127727287302031282 26529830475861534)) (.seq (.w4 124345490180214194 212628815157862 123217408483067622 65133593638931526) (.seq (.w4 121391733893304261 237215392478334498 67767216008405746 239890847930322310) (.w4 212289504611790 85642977227638502 9260746267233866 142074728704573845)))))) (.seq (.seq (.seq (.seq (.w4 211563948740130 320953961879504614 237779781299539862 144330690220691399) (.w4 294353434245632007 289712073564555078 14713976015884270 237780210848306850)) (.seq (.w4 144330067559648714 171066487968402875 121952806921247830 274368534804762566) (.w4 9222186230809774 124492210625908294 6403596645112482 38774099329089962))) (.seq (.seq (.w4 122091667376506486 69457844005963346 128427242653027862 65095304096189902) (.w4 83529784720532387 277191243092920666 83811457180962054 111960097284753250)) (.seq (.w4 141235509284512690 308569943346450342 119985037640664918 85648556434197290) (.seq (.w4 137856125853568586 140108441132797778 110551034533190246 144996785097609110) (.w4 66361159676268906 69069029155866470 320817764184431149 66079289536484778))))) (.seq (.seq (.seq (.w4 124345833845364486 128707501952142406 117835643845941862 124061180584594286) (.w4 100663574217431654 127158436204186514 35537347648488162 140389018384276070)) (.seq (.w4 228776357319744162 212246674999098 35581302344582886 118297819753944397) (.w4 213573852549027070 102530771622236186 66506037512965382 98308174405109594))) (.seq (.seq (.w4 107736563927420022 69316290652085998 25966854846484014 140108432541289906) (.w4 239890422714273822 110591737942576714 115337273256779009 37088114227088958)) (.seq (.w4 65517237286931526 35540139323492158 65098070064696858 124208089951571798) (.seq (.w4 212246662161414 259137185790887654 144331450571759906 213857144172517154) (.w4 129130573416041266 324474542218610506 131663942816697810 64845981045948842))))))))
def a25 : List (Nat × Nat) := [(549,123319621092651964942196883),(185,792319408243763261820174180384),(715,347127563356269224015729988130235938340929),(1025,86444025665420532799234062),(490,982997237754828776247330930864),(740,348491517433444020816477602527709779329089),(997,900816142607065120),(460,26114312647311632374531181261011967702419680282049669784526880)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 278171526297618001 211301784292914 137996902055610086 208369759678995046) (.w4 126594750705276014 316456727461039798 281971309584516370 51022173786013706)) (.seq (.w4 131523454341947222 36665901783256462 283378886355652042 144612148271976094) (.seq (.w4 6412044880385134 128426980365766482 128568980724977102 324477600290899338) (.w4 38780434519887410 140000512769721014 13162895991180841 144612148271976330)))) (.seq (.seq (.w4 173182635684598894 66080062636755498 128004682206612758 28359675613220414) (.seq (.w4 36669685794278854 138560277220099890 239890848102419914 24418411648323234) (.w4 56929836641748006 6407479431859742 124345490177458182 127866989663555410))) (.seq (.w4 316414131084398486 125049529799347906 76497355489218134 138278806528264110) (.seq (.w4 56929836829052370 6407479431859742 75652883372641858 123785499460176426) (.w4 28362510291897806 140389546635625490 228769859034225546 124202729701835814))))) (.seq (.seq (.seq (.w4 144611997901857798 280146618754964363 122236867525545990 324474692638677898) (.w4 131523205328342482 14992337233055390 25123537899684942 237780270925289830)) (.seq (.w4 173181536193649547 127023153291924162 324477260895945702 5000203296902610) (.seq (.w4 278169168336323254 6407840069127750 124345490177458182 188765229053188710) (.w4 64779715207827138 112381406789602842 253965318305679446 355737128863870)))) (.seq (.seq (.w4 158268078173782390 144612148264898146 124065252248589422 124204709715710778) (.seq (.w4 131807978732463110 24418411648323230 123076456168752166 278171526269962118) (.w4 6407840069127750 124345490177458182 49928361529773906 155594907770488809))) (.seq (.w4 122093565975267454 83811689185183871 308571730064377690 143488090906103282) (.seq (.w4 125894096434696874 124489564926054222 187959340610588082 83213598794910402) (.w4 128847732705267142 109848571237697374 137861786694913046 111960427970372614)))))) (.seq (.seq (.seq (.seq (.w4 66219163843104290 100842175075518798 127726591478009418 35116071417873102) (.w4 127863931882507806 62135607557296022 56932525370969666 137579056549960294)) (.seq (.w4 60456387182920606 129128108061171138 131524785798974518 66220404976979614) (.seq (.w4 208362575326546254 76494718330932898 14989322166274866 124483491871138822) (.w4 49895204183546530 128572184733878150 211301784292914 237780197911365350)))) (.seq (.seq (.w4 139685751828973138 65238962060955291 66220405040160294 23574253116000590) (.seq (.w4 124492210627482306 38773923232682014 127584891916717614 25547781977999486) (.w4 67766623323888290 128572184733877222 137995003560657078 124345490242340434))) (.seq (.w4 144333550786383410 100840744840140578 49895204184591946 278171526269962118) (.seq (.w4 239896951077277254 6407350443380386 56930210267988394 6445996570250802) (.w4 66360167526631745 145033303997746270 70302848823140930 66219163776391338))))) (.seq (.seq (.seq (.w4 23716631281862990 25263098685230638 139686168536482514 100560781626114742) (.seq (.w4 208366256156377270 127863802894028450 324470736931065750 124484204678546510) (.w4 123113874109176482 144616877034770413 168959372953850494 228770855462933119))) (.seq (.w4 166563592733527582 324474009776361478 128426980584525266 38773923232681422) (.seq (.w4 127861745542955014 126069451558948758 155587602032429029 138313986615480830) (.w4 259176977670803437 128432860289762002 140389546634972622 62135607587443394)))) (.seq (.seq (.w4 291439410582457810 67770716336232805 121809784506486266 128426980477051910) (.seq (.w4 211851414015438 140389546665248486 6410876585577958 127620974030818858) (.w4 127582413935550553 239890847928750786 38776972765105826 140389546670096390))) (.seq (.w4 118855601940044390 126597277307312390 36528175129232166 128291100567213622) (.seq (.w4 20055725876255078 259168821507723070 124492210613063522 37366548457790114) (.w4 122091667376506642 143208183330702930 127863888912253650 4023433367446)))))))
def a26 : List (Nat × Nat) := [(1230,12987084341975980810272),(543,37222603118404418305741693764425056321),(595,1341991083180964192104515715212),(45,1008916277559304224),(1183,243969749073897581739122504396256299086427107512016910),(895,72845160122125244480880671),(982,37388756635208693339849993495547838494),(2070,60451714972054759047168014),(1689,72845160122125245890437152),(936,18636376171018426575965730151927466428372474970144)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 43 then (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27d84fac9f513e927d04f9c9f313e527c84f8c9f113e127c04f7c9ef0c6518c631645fb8bc317262a9c5478a87150c2a105418a8014f029d05338a58134026744cd899a132c255848d88ec111420d441587600ddc1b2835b065a0aea14f829d05380a16135425984b006020bf817d82af03ee05d80488016 else 0x285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed) else (if page < 3 then 0x28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d else (if page < 4 then 0x295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d else 0x29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad))) else (if page < 7 then (if page < 6 then 0x2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed else 0x2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d) else (if page < 8 then 0x2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d else (if page < 9 then 0x2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad else 0x2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d else 0x2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d) else (if page < 13 then 0x2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad else (if page < 14 then 0x2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed else 0x2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d))) else (if page < 18 then (if page < 16 then 0x2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d else (if page < 17 then 0x2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad else 0x305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed)) else (if page < 19 then 0x30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d else (if page < 20 then 0x315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d else 0x31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed else 0x32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d) else (if page < 24 then 0x335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6630cc599893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d else (if page < 25 then 0x33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af else 0x345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef))) else (if page < 29 then (if page < 27 then 0x34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f else (if page < 28 then 0x355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f else 0x35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf)) else (if page < 30 then 0x365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef else (if page < 31 then 0x36de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d74dae1b5b36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f else 0x375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b70)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x37de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0 else 0x385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf0) else (if page < 35 then 0x38de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30 else (if page < 36 then 0x395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c70 else 0x39de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0))) else (if page < 40 then (if page < 38 then 0x3a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf0 else (if page < 39 then 0x3ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d30 else 0x3b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275dcebb1d753ae875c8eb89d70)) else (if page < 41 then 0x3be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db2 else (if page < 42 then 0x3c6a78d0f191e313c6078bcf171e2d3c5878acf151e293c50789cf131e243c467888f109e203c3e7878f0e9e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df2 else 0x3cec79d4f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e36)))))) else (if page < 65 then (if page < 54 then (if page < 48 then (if page < 45 then (if page < 44 then 0x3d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e77 else 0x3dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb7) else (if page < 46 then 0x3e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef8 else (if page < 47 then 0x3ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f38 else 0x3f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f79))) else (if page < 51 then (if page < 49 then 0x3ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb9 else (if page < 50 then 0x407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff9 else 0x40fe81f903ea07c40f681e903ca07740ea81d1039a07240e081bd037206d40d881a9034a06640ca8191031a06240c2818102fa05e40ba817102da05a40b0815d02b205540a8814d029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039)) else (if page < 52 then 0x418c831506220c34184830506020bf417c82f505d20b9417082dd05b20b5416882cd058a0b0415e82b9056a0ac415682a9054a0a7414c829505220a341448285050209e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a088410e8219042a08441068209040a080 else (if page < 53 then 0x42268449088a110421e8439086a10c42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ec83d507a20f341e483c507820ef41dc83b507620eb41d48399072a0e341c4837906ea0db41b4836506c20d741ac8355069a0d241a2833906620cb4194832506420c7 else 0x42a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa114)))) else (if page < 59 then (if page < 56 then (if page < 55 then 0x434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42186430a86110c1217f42fc85e10bba17642e485c50b8216f42da85b10b5a16942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab2155 else 0x43d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121bf437886ed0dd21b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434c86950d221a3) else (if page < 57 then 0x4450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e9 else (if page < 58 then 0x44d289a1133a26644ca8991131a26244c2898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446888cd1192231446088bd117222d445888ad1152229 else 0x45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a))) else (if page < 62 then (if page < 60 then 0x45d68ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0515fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa else (if page < 61 then 0x46588cad194a328464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc9178a2f045de8bb9176a2ec else 0x46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d)) else (if page < 63 then 0x47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d else (if page < 64 then 0x47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad else 0x485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a905120924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed))))) else (if page < 76 then (if page < 70 then (if page < 67 then (if page < 66 then 0x48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e else 0x496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e929925224a34942928124f249c4936926924ca498492e925924aa49449269249248a490491e9239246248b491492252442487490c9211241a4824902920123f247c48f691e523c247648ea91d1239a47248e291c1237a46e) else (if page < 68 then 0x4a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c9278a4f049d693a9274a4e849ca939126ea4dc49b0935d26b24d549a8934d26924d149a09339265a4c8498e9309260a4bf497c92e925ca4b8 else (if page < 69 then 0x4ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94c1297a52d4a5894ad29425274a4c949529225234a3e947928da51a4a32945928aa514 else 0x4b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a564))) else (if page < 73 then (if page < 71 then 0x4bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a4 else (if page < 72 then 0x4c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e4 else 0x4cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a624)) else (if page < 74 then 0x4d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a664 else (if page < 75 then 0x4dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a4 else 0x4e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e4)))) else (if page < 81 then (if page < 78 then (if page < 77 then 0x4ec69d893b0a7604ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c99392a724 else 0x4f489e8d3d127a14f409e7d3cf279d4f389e6d3cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c4ed69da93b4a7684ece9d993b2a764) else (if page < 79 then 0x4fd09f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7bf4f7c9ef53de27bb4f749ee53dc27b74f6c9ed53da27b24f629ec13d7a7ae4f5a9eb13d5a7aa4f509e9d3d327a5 else (if page < 80 then 0x5050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e9 else 0x50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942ea85c50b6a16942ca85750aca15542a285250a2a141427a84e509aa12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad4152829))) else (if page < 84 then (if page < 82 then 0x516ea2d545a28b35164a2c545828af515ca2b545628ab5152a2a1453a8a6514aa291451a8a25142a28144fa89e513aa27144da89a5132a25d449a8915120a23d446a88b5114a22144328855108a209440a88050fea1f943ea87c50f6a1e943ca87850eea1d943aa87450e6a1c9438a87050dea1b9436a86c else (if page < 83 then 0x520ca415481290151fea3f947ea8fc51f6a3e947ca8f751eca3d547a28f351e4a3c547828ef51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8c95190a31d46328c5517ca2f145da8b9 else 0x52bea5794ada95a52b0a55d4ab295452a6a5454a8294d5296a5294a4a947528ca5114a12941527ea4f549e293b5274a4e549c2937526ca4d5499a9325262a4c1497a92e525aa4ad4952928524ea499492a9245246a489490a920523ea47548e291b5230a45d48b29155226a449487290d5218a429484a907)) else (if page < 85 then 0x57d4b9017f1afa959eca8f581f2ea35996bd216f9ad96603abce576eacf153d6bf397b23129649ebae57d52edf5d26bac96cbae7b5f94bc2191b305d53f4ba9952bb07455d0c889877af525d60c22d8eab17163f4adfd84a31db60d8c4558d2ad706134b2c98c4b235549ac8e584baf2f52c6a5894b0a960 else (if page < 86 then 0x54c8c3f9650b05a54fac0416f12f595438c1e5699ae6058a6c84d8c2b1846360c6b569faa595db4c7bd75aac72641eb8cd87531265f66b33d6ca2d8856fcc6815a5ae7d62e0a9055e42e5d589abe1581a32a462caba81802324561d2a78189b2fe75d7ebd8989d2cef5c0ec7fd8af31195d96c69d962af0f else 0xb5d1832b1e25b44b52d735a9f9583eafad74d2db15960aed96e6ac97550aafc57bd2b5356c0aab97edab265440bcf17af2cc15452ae157922a175832bc955ef310c5f8aaac55722c175a22b93d5bcac3059c8c6c959eaa5b)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10700 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10700)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 47, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5551) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2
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
