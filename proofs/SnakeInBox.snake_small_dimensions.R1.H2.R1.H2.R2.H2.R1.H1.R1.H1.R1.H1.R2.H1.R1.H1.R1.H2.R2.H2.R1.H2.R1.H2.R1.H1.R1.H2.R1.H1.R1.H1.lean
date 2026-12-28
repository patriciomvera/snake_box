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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4241080410103040810104000f903740db03680d8035c0d403480d103400cf03380c402d80b202c40af02b80ad02ac0a702940a402880a1028009a0254094024c0920244090023408a022408601b806d01b006001680540130045010c03f00f803d00f003b006c01a00640180058014 else (if page < 2 then 0x7241c8071c1c607101c307081bf06f81bd06e81ad0668199065c1960650192063c18d063018b060c18205b816c05ac164058415f0578157053c14e052814204fc13d04f013904dc13604d013304c813104c012f04b812d04b0129049c1260494124047c1190454114043410c042c10a else 0xa4c28009c026f09b826d09ac26a09a42630988260097825b096024e092423f08a4225087c21b08602170858211083c20d082c20a08242050810203080820108001ff07f81fd07f01fb07e81f907e01f707d81f507d01f307c81f107c01ee07b41ec07ac1ea07a01e707941e407881ca)) else (if page < 5 then (if page < 4 then 0xc143040c0c3020c043000bf82fd0bf02fb0be82f60bd02ef0bb82ec0bac2e10b802de0b642d70b582d30b482d10b402cf0b342cc0b2c2ca0b242c70b182c50b102c10b002bf0af82bb0adc2b60acc2b00ab82ad0ab02aa0aa02a50a902a30a882a10a8029f0a7829d0a602960a54294 else 0x121047e11f447c11ec47a11e447811d447311c845f116c45a115c454113c44c112844811184451110443110844010f043410bc42d10b042b103440c102c40a10244080fec3da0f5c3d30f383c40f0c3c20f043c00ee83b50eb83ad0eb03ab0ea438a0e243880e1c3860d083400cf4337) else (if page < 6 then 0x164c59116405891614581160057f15e457815dc57615b456c15ac56a1548550153854d151854014f853c14e853814ac52a14a452714845181458514143c50d143050b1428509141c506141450314004f613a84c212fc4b812dc4b612d44b212b44ac12ac4981250493124048e122c488 else 0x1a186851a106831a0067c19d067019a866919a066719986651990663198065f197865d19686561954654194c652194464d1930648191c63318c863118c062f18b862918a062618785f717d45f317c85f017b85ed17a05b616d05b316c85b116b05ab16a85a916a05a1167c5961654594))) else (if page < 10 then (if page < 8 then 0x1c907211c8071f1c7871d1c7071b1c687191c607171c587151c507131c487111c287091c207041c047001bf86f51bc06ef1bb86ed1ba06e41b806dd1b5c6d21b346cc1b2c6ca1b206c61b146be1aec6b91adc6b61acc6b11aa86a41a8869a1a646961a546941a4c6921a446901a38689 else (if page < 9 then 0x1f547d21f447cf1f307cb1f207c71f187c51f107c31f087c11ef07ba1ecc7a61e9079f1e6c79a1e587951e507921e3c78e1e2c78a1e247881e1c7861e147841e0c7821e0077f1df877d1dec7791ddc7761dd07641d8c7611d8075f1d787571d5874f1cd472c1cac72a1ca47271c98725 else 0x2140848211c846211483920e083720d883520d082b20a882920a08272098825208c8222084820207c81b2068818205480f203480b2028809201c806201480320047ff1ff87fd1ff07fb1fe87f91fe07f71fd87f51fd07f21fc47ee1fb47ec1fac7ea1f987e51f887dc1f6c7da1f607d7)) else (if page < 12 then (if page < 11 then 0x253894d250493d24e092f24b092b24a891e247491c246c91a2464918245c916245491424489102420904240c90123ec8fa23e08ed23b08eb23848da23608be22f48bc22ec8ba22d88a922a088e223488b2228889221c8852210883220888121d487421cc87221c487021bc863218085f else 0x2830a0a2824a08281ca0628089ef27b89ed27b09eb277c9dd276c9d727549d427489c927209c726f49bc26e49b626d49b026bc9ae26b49ac26ac9aa26949a0267c99e267499c266c99a2660995264c97d25f097325c897025bc96e25b496b257495b2568958255c954254c951254094f) else (if page < 13 then 0x2a7ca9d2a64a952a4ca912a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a7f29f8a7629d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622980a5c296ca5a2944a4d2910a422900a3728cca3228c4a3028bca2e28b0a2b28a4a282848a112840a0f2838a0d else 0x2ffcbfd2fecbf92fd4bf32fc4bef2f44bcd2f2cbc92f1cbc52f04bbf2ef0ba32e7cb9d2e6cb992e5cb952e44b8f2e34b8b2e24b852e04b7d2decb792ddcb752dccb6f2db4b6b2da4b672d8cb602d78b592d5cb552d4cb512d34b4b2d1cb432d04b3f2adcab32ac4aaf2aacaa52a8caa1)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x44190fe43c90e743890d9433d0b342b50a942990a53274c95324cc8f3234c89321cc85320cc8131f4c7b31e4c7731d4c7131bcc6d31acc69315cc533144c4f312cc493114c3f30f4c3b30e4c3730ccc3130b0c2a30a0c263090c203078c1c305cc15304cc11303cc0b3024c07300cc01 else (if page < 16 then 0x4fe53f44fc53f04fbd3ee4fb53ec4fad3824dfd3744da93644d593494cfd3394cc132a4c8931e4c513064be12e74b592c64ae52b44a9d2a34a6128d4a15274498d252490d23a4891219484520047c11e247611d147151b846bd1a5465d18945ed16c457914f450d13b44cd126446510d else 0x53594d553514d3532d4ca53254c852b94a952a14a2528149e526d49952614975259495523d48c51ed47a51e147551c546f51b946d51ad46a5189460515d4565155454512544751154435109441510143d50f143b50e943950e143750d943150b9422508541f507941d50613fc4fed3fa)) else (if page < 19 then (if page < 18 then 0x594d651593964d591963d58e163658cd63258c162b589d60b582960357595cf57215b856c95ad5685593563558b561557055b956555895605565557555154c5525546550d53754d153354c152f54a151e547151b546951954515135449511544150f543950d543150654054fb53d54ef else 0x5e3578c5e2d7845dc576a5d9d7625d7d75c5d6d75a5d557495d157445d0d7425cf573a5cdd7345ccd7325cc172e5ca97235c5170e5c357065c0d6dd5b356b65a8d6a25a656975a596955a516915a2d6855a0d67a59e167659cd67159c166e59a56685991661597565c5969658595d655) else (if page < 20 then 0x6461913642590364098fe63d58ee63b18e1636d8da62f18b262b58a3624987661b18686199859610d83b60bd82d60918135ffd7fe5ff57fc5fe97f95fd97ea5fa57e75f8d7de5f717d95f3d7c85ef97bb5ec57ae5eb17ab5ea97a15e8179e5e697995e617975e517935e457905e3d78e else 0x6d2db456cf5b396cadb1c6c69b166c55b136c2dafc6be5aed6b71ad86b59ad56b21ac06ac1a9d6a09a7e69f1a7b69e5a6c6985a5f6961a556951a4468e9a2c689da156845a1068259fb679d9e067659d767399cc67099bc66b99a8668599e662997c658d949651193a64dd92d64a5920))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x74f1d23747dd0f73fdcfe73f5ce57361cd77349cd0733dcca7311cbf72c5caf72b5cac7259c947229c897215c837201c6971a1c5e715dc5570f9c367089c1c7065c157031c047001bff6f9dbe66f91bdd6f71bd66f4dbd16f3dbc26e49b8e6e35b866e09b6f6db9b656d6db586d39b4d else 0x7c55f107c21f067c01eeb7b7dedc7b69ed27b35ec77b19ec47afdeba7ad5e9c7a19e757989e2f78b1e2b78a9e0f7835e0a7811e0177d9df477c9deb7785dd9774ddca7725dc37709db876d1db376c5dac76a1da37659d957651d8b7629d867605d8075f9d7c75e5d667579d56754dd50) else (if page < 24 then 0x83ce0f2838a0e183520c283020b982de0b682d60b482ca0b082be0a7828a0a1828209f827609c8266096824a08381ea07081b20618092007800dfef7fa1fdc7f5dfd67f21fc27f01fbe7ef5fbc7ed5fa77e71f9b7e55f817dddf767dbdf6e7da9f4f7d31f457d09f3d7cedf3a7cddf2a else 0x889a224888e220886a219883620a8822207880e20188021fe87ea1f987de1f5879e1e587821dc876a1d3874a1d1873a1ca87261c786fe1bd86ee1b886ca1af86b61ab86a21a2867a19a865a194864e18d85e616a853a13a84ae128848e120846a1168456114844e10d8416104840a100)) else (if page < 27 then (if page < 26 then 0x8b8e2d98b5e2d68b4a2d08b3a2cd8b222c78b162c28b062bf8ae22b78ada2b48ac62ae8ab22aa8a9e29e8a7629a8a5e2948a4e2928a3e28e8a1e2868a0628089fe27e89f627c89de27689d6269899a263897e25a8966258895e246890e242890623f88e223788c222f88b222a88a6227 else 0x93664d793564d4934e4d292e647c91c646e916244490fe43590ca4319032403900a3f58fce3f08fba3e98f923a98de63788dde3768dd63748dca3708dbe36e8dae3698da23668d923638d763558d4e34c8d223458d123438d063408cfa33d8cf233a8cc232e8ca23228c463098c1a2f1) else (if page < 28 then 0x985a61598526129846610983660c982e609982260498025ff97fa5f997da5f497ce5f297c65eb97aa5e8979e5e697965e4978e5e297865e0977e5dd976e5cb96f65a9968e59c965e58d95a65639576558950a53794ca527945a50493e64f093ba4ec93ae4ea93a64e893964dd93724db else 0x26c79afe6929a2667f998665d996e65a9966658995e653994a64b9916644990e642990664098fa63d98f263b98ea63998c6628989e6259892622988661f987a61c9862617)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1831 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 39, refAt (1792+i.val)<9928 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1831) : refAt i<9928 := by
  by_cases he0_14 : i<896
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
    · by_cases he21_25 : i<1600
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
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4874, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<1831) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4874, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 37507788352724121 211121265639458 10203805071245642 198938540824921406) (.w4 257342000018562198 200339816860032142 149819559634082954 116042463772217342)) (.seq (.w4 197673643079566250 111960711545032346 256217105309171778 247352241299852794) (.w4 116185914711314526 228913018904842918 194716948839728546 159949257281831370))) (.seq (.seq (.w4 36944812796743722 148412253661888522 2323175835765314 147428624465467050) (.w4 132651261133784774 203725359265028554 144189952840896610 197673643079569414)) (.seq (.w4 132368248632843378 247350780929186342 80294681149018346 58202474238252678) (.w4 217373085933832210 114771913567311262 39055780633968650 33007470196626994)))) (.seq (.seq (.seq (.w4 125895913186073198 61014200410641974 257060722811670202 130819998938764958) (.w4 131527002040111102 235528694454096098 217372282781863419 200201527571190794)) (.seq (.w4 202451106787036762 257060722652155386 247352241217935018 256218629970661470) (.w4 130823336078806706 152074043918192638 114778376619004006 121251456025429702))) (.seq (.seq (.w4 7529672530005594 247352241220161634 144048811693510750 197673643079568610) (.w4 132368248632843378 61052730469456422 114775121874982457 50737559119141202)) (.seq (.w4 59181924237641114 61013457228203702 200062855993167970 197670331575376758) (.seq (.w4 257058648249408626 144048811743057566 147708634960432794 132646244758881991) (.w4 40045267925139466 200203520532614746 219764983351417806 156151745970377742)))))) (.seq (.seq (.seq (.seq (.w4 217374928639957342 51300508935325466 50455942253316538 59181924237772446) (.w4 147567012566730422 247350652079902834 153619617976356014 53272586139799674)) (.seq (.w4 256218630071846894 130823336078806706 152074043918192638 191582663103156326) (.w4 51020249454940698 149676455677461926 191581048222453922 149677112830661146))) (.seq (.seq (.w4 121212974059688098 250449243425801018 92398660269838842 40039826200528582) (.w4 144190202012700714 70163498548396962 53272229676648430 151647454805952042)) (.seq (.w4 149960323028684806 123078350355110774 197673067440315530 256922502081092722) (.w4 131523578888917094 26923005857831462 143629811679041058 257344031634296798)))) (.seq (.seq (.seq (.w4 187676861720497526 92114225926052178 192040247973839778 27936668486272970) (.w4 40180563663323454 145596021968929906 144190133248923194 200062989140955142)) (.seq (.w4 148412369564801910 112949099450403394 197673647219344874 256922502081092722) (.w4 235528200543735430 111958533992550626 196265790371630506 250446241124779466))) (.seq (.seq (.w4 29203915771419182 50597208081764446 149960481939458786 50737567681416566) (.w4 148414641572091938 197667982177013858 257058648249408626 152070870054147742)) (.seq (.w4 235528582783504486 74808544376030015 127158848388139262 142919076411018814) (.seq (.w4 177822128090978862 8797194692002870 76439866638354 212871543703798562) (.w4 199214410866164542 147990036841041054 144330694641913974 247352241222389990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61016966247288926 50456642400357486 98307835073858270 150380997799512986) (.w4 187677140975816974 114778055378011698 92398664516704594 112105254282397678)) (.seq (.w4 256922502015028546 256218629966597766 147708033587285658 100985368138586662) (.w4 124453346498121390 21324398931413154 158119906157725050 87892741316219122))) (.seq (.seq (.w4 148273500483160358 115196088930601178 50738993625629874 147567785690470434) (.w4 144048811693513866 256218630071720558 235528226321010330 40571626016280678)) (.seq (.w4 71612325629942 247352241203905762 55808141584699486 250443986239949378) (.w4 112664880019609562 116040492324690818 102533481566374874 148411184218965410)))) (.seq (.seq (.seq (.w4 130821712630845538 197673643079569406 132368248632843378 41172675476003366) (.w4 102535100919387810 148274788940192718 79731826808657394 228068602628081058)) (.seq (.w4 147708390049779834 152074043918192738 148694620909441138 253400491430187806) (.w4 190066890891659462 91838759696535226 95213886691412834 238061002893103262))) (.seq (.seq (.w4 187677140950781038 53271319124444722 250444875470935710 257058897354627034) (.w4 132371426970243190 114778055378012378 144048811642001746 235528200547012710)) (.seq (.w4 78992964557803746 132647537538567386 148128081367599398 132371426970243190) (.seq (.w4 217370599174773898 130820024681696446 131523686278828030 40569456987019814) (.w4 28078230586459278 29208116420744726 209210221553189794 242989215840934446)))))) (.seq (.seq (.seq (.seq (.w4 132226381460341906 161925461995494350 163048080431191342 55805319763793110) (.w4 114778055378012610 61013457255209298 116045903956346862 256922502179523138)) (.seq (.w4 132368137079821810 149678822261591686 144049460183371878 152352976286191618) (.w4 147430067643554342 493833229995675 225537896051835906 113650171283444354))) (.seq (.seq (.w4 130854182479659454 132399013368106321 162206610479453161 115901898087536682) (.w4 69282979804679338 85958867804293526 222013759396715645 147708497413868834)) (.seq (.w4 145456693423838774 163894390841182615 44122738087232734 217932535441850370) (.w4 186972388244128226 113366329808063702 113084751655540610 148271460279849942)))) (.seq (.seq (.seq (.w4 152915939131985926 200058818692189406 115198073204841334 148127982658192530) (.w4 75929835774873706 50598316168514002 85923709320104674 149817944897950210)) (.seq (.w4 50457247972395994 149960481939458782 114211154108418734 97182175758586162) (.w4 110833587518642726 113647559985794714 217370599165594758 114775925164544122))) (.seq (.seq (.w4 121816132454487939 113930989035133550 132368557853972354 93663953242101054) (.w4 209631428964977326 108441200552117658 50738851783706230 153621602202751154)) (.seq (.w4 147708514619428970 235527672268263586 113650021055534646 41169218025229390) (.seq (.w4 211778749337374842 238058752221187717 41170154330201218 147430067643547854) (.w4 111393813370995514 50355319821767754 0 0))))))))
def a0 : List (Nat × Nat) := [(498,71617310586851196124882817068039299217),(654,89395735030474445924971236499288907921),(934,15033589833),(929,1360495199298561566239544012140150551484776459),(940,5829873769652152393739),(1152,3114405126577936888008513882626423601361196239689432170643),(610,1064700371992988601347172810894),(613,2308406185844212013717450238604184393657720860),(1504,23112303046486562363976632383707458029035159248941),(531,32070607214614357917325592910029381661),(357,3588224642904308953729217181772859338473648039912637006741791183842771368150830150080608679854088)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69882689276544405 50741574877513574 75507971119187358 49332400457060006) (.w4 42295607649174422 122936728160636586 7248034364459086 153056659436408930)) (.seq (.w4 200063006321217770 112804565225380726 245940017286156326 147710455969288514) (.w4 114213039636287582 53519423332617406 147427022524455310 230214746166332590))) (.seq (.seq (.w4 162203234675788461 212731738158470462 103937901560403222 53834131634981906) (.w4 50878159013218246 231726054895453810 155307810684995846 94230210461242194)) (.seq (.w4 148130709904887930 149819564059725982 235527672270229670 131522565260643550) (.w4 33114957094521990 43840554574348962 44122046597502506 17521823742755766)))) (.seq (.seq (.seq (.w4 203014490540808242 55522539186624374 94788328536606106 29064574234855734) (.w4 207098905646006322 130679596358897854 115194890693972458 147708514619428970)) (.seq (.w4 114213112652173466 152634455557869566 110834253256659194 15695672473095834) (.w4 145456693423838774 256781742118112446 166569786269699490 66500587158181142))) (.seq (.seq (.w4 102388062636934558 150805250494764798 92537980299317434 147567768525674706) (.w4 114213035340664946 131522565260644350 236087156052105563 186976910954398498)) (.seq (.w4 186410563694431778 132366736789803934 148127982658196078 147430067643551850) (.seq (.w4 191337565444312226 106753956999924354 235527152527150238 103374543583644278) (.w4 153619557803558298 50738546860167334 147567764246960162 114212485550509246)))))) (.seq (.seq (.seq (.seq (.w4 123223507332535475 186411362527679442 147430067643547698 50738830381614642) (.w4 147567764246960162 94226563908180518 145455696958265690 188206896183577734)) (.seq (.w4 154746557243918322 97182364788263602 92260057241159286 147851700239927926) (.w4 235528694468776034 145455636754009166 171599872632360126 190915254168918618))) (.seq (.seq (.w4 66641346267649302 95352910490961366 50597826505017798 220611255100573094) (.w4 155451155313007442 71568068784360054 186410821494968922 147567768510601090)) (.seq (.w4 147708493146558578 114213112652173474 114071202717437950 112804543750540366) (.w4 212165240497018755 121110434918368058 103096607750949330 220607793309878118)))) (.seq (.seq (.seq (.w4 151646196380669954 92822985879786258 147848749525830430 147708561864593506) (.w4 110834240405573794 94228277511523462 114071219812113150 200064449295355546)) (.seq (.w4 40039826200531038 247350776619405354 222615926892204266 117589571007742037) (.w4 66641333386680214 75507971094676898 27095443306519122 147563310254719750))) (.seq (.seq (.w4 152634477039915110 200058818691009694 75545590803405686 162203234675788461) (.w4 189931732592956734 103937901560400582 53834131634981906 50878159013218246)) (.seq (.w4 231726054895453810 155306122762848518 147567768544942926 149819564061823090) (.seq (.w4 113649058971848870 94228277601963086 114071219812113150 200064449295355546) (.w4 351957563543646 152070878540399730 144332756228578166 17381600647026870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 87018025018130910 13584962296023170 113927720644975034 29069491883410178) (.w4 87896958944477234 89721692914517618 75510247523420658 352696288483510)) (.seq (.w4 200203520336397426 149678839456665250 152352735739973858 131522565261036702) (.w4 147430067643548094 90006959433684866 88737758987227402 114213035340531158))) (.seq (.seq (.w4 75545427579834366 121951200542263721 59464266797354390 59218779434324082) (.w4 75510475191686377 98026506154609666 16962374242731422 33147082289515746)) (.seq (.w4 199780264196117166 8655602601103382 231727751365722802 2744924367553286) (.w4 23432802574598402 200203520548865138 149538149212688474 144190197671858338)))) (.seq (.seq (.seq (.w4 152493718076854278 110834253256658142 15695672473095834 111822727132157826) (.w4 247352241082138830 57034892606509150 51159784319288742 57108752195983134)) (.seq (.w4 57074710190689993 24418368810191006 161496514959840786 94226563908704122) (.w4 146864055314225662 47083761654108174 40180838545425490 492600537317886))) (.seq (.seq (.w4 27092823380656934 7248034364457914 144048304832187498 152775193046224898) (.w4 115901335526904058 247352241095117982 33607868032815198 2182571569519213)) (.seq (.w4 38633576684127294 351863247537198 40041046039529982 92259533343494358) (.seq (.w4 120967580083882614 144049395758862438 235528836199157762 143768032419712666) (.w4 147430067643551726 92260632835162807 148130718578051766 235528582768038042)))))) (.seq (.seq (.seq (.seq (.w4 96514746374491214 121956122505448693 94789634237468106 97045140477776150) (.w4 51018883651668586 81277658368771698 147567768426449530 114213035340664946)) (.seq (.w4 247352241299853310 131522565261037662 207101869277085975 116746357477802330) (.w4 162200185140744406 121952845581588938 96201282509147610 96480244902464134))) (.seq (.seq (.w4 103937497836492842 51018883651669010 81277658368771698 148130709904886394) (.w4 114213048227270758 235528836199157758 114072233520600630 96515420718959694)) (.seq (.w4 151121381594566021 197246993711831025 151082692515534762 38633576684127294) (.w4 639849198847022 40324380726591498 145597559538123890 148410557037221434)))) (.seq (.seq (.seq (.w4 9784199753436542 153056595013603430 152352735767891966 247352241299853554) (.w4 114071271340052574 33572683606595458 197246993892409623 38211226854561706)) (.seq (.w4 37648457138244946 351863247536234 40324380726595782 145597559538123890) (.w4 148410557037221434 149819564035083646 144189952861606054 235528844796563462))) (.seq (.seq (.w4 131523682076661302 153621430424374494 9781906159507638 43841039775733223) (.w4 113646507751965142 215685751091465418 16543919922806830 14430632714245238)) (.seq (.w4 211958824763818 39759558083936258 145600308317193330 144330965222889018) (.seq (.w4 152915939132117226 147430067643554342 241752471414705322 235386664103251657) (.w4 99856746353858302 194152431189692786 219256866 0))))))))
def a1 : List (Nat × Nat) := [(1622,23112604109270829516371273707033485682647524515899),(1504,42040750305078845459534657136464715821),(1646,90673605705498565934350348),(1581,42041014020974068297075357359974866989),(536,90060328748436504834178787628404572233),(405,34563660287104981372266039312731193368),(238,344397826499205902004507938283516716228637),(173,344400153013319039395199620872310351953935),(685,23112303030150017684537498381150198684832195903502),(1073,344404805960420636891161131553188595351580),(69,344397826499205902004507938283516716228648),(1401,2821306994681494771511405856149550329258942478),(117,275398975885235419885242225362557924955921228650201099),(1717,1183206297191503139842020891334099229592518173977498320910),(1672,37323970728074681502565493132756447012288063902691192191769009777758107707347503344245509869195837451)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148410497000479265 217653989857758862 50596675481569990 58478198139848106) (.w4 197246469781259878 147708514619428970 110834253370167294 200058818691141274)) (.seq (.w4 222582799749553014 123327244650873786 232292290554167358 147708497424222782) (.w4 247352241299853310 131522062746849374 159244534867729111 38215852382945750))) (.seq (.seq (.w4 37648457257386402 15130480482648858 40039821879869850 241722745976854014) (.w4 88174998037269658 58478198133163422 24420834080917094 197247977372192750)) (.seq (.w4 33566189577765470 149819564060381290 144189952861606114 152493718076854278) (.w4 115904509430796530 112945848155311274 147430067643548094 130922074173282178)))) (.seq (.seq (.seq (.w4 114638185646721598 37648457139160102 200203520366411786 58055758077696726) (.w4 24420834080917094 144049391462322282 235528836199157762 143767358105128158)) (.seq (.w4 147430067643551726 96337626252221143 131526370629983050 133073791492718871) (.w4 99717347890400414 71571384566224102 94648853669025254 102386821422846230))) (.seq (.seq (.w4 63685841724443334 149960357382918302 131522565374151854 27236180876529934) (.w4 200062718522098110 241717523298327414 208825710332806074 149540550101766409)) (.seq (.w4 111535147943693486 41449494741451234 144330690274069278 112804543734287582) (.seq (.w4 183487778217591290 213993655525512677 185565468718468674 148412309468809790) (.w4 147706985556283982 131526370602193062 23436204305747078 40039826200527618)))))) (.seq (.seq (.seq (.seq (.w4 113649883572673074 200058818719580986 222577362408771678 211744200763052074) (.w4 99717901779308550 208786939577702746 27937106597710686 247350578965446666)) (.seq (.w4 131523832304570366 33572683660725382 123357407270044315 94648853619347826) (.w4 185845174121467066 28363996235497494 92256479580193566 147004307472847186))) (.seq (.seq (.w4 152070255859663514 247352241222389758 211742998064336990 102640191094462646) (.w4 57637746054597482 121529902900513030 148130718480800254 188275588780198518)) (.seq (.w4 183458563934459945 111257711260276450 174866627871311970 56086760385877830) (.w4 58056986430211518 102669541878334886 71570405255482226 144049382872387690)))) (.seq (.seq (.seq (.w4 112804479309781542 99857261720963702 256782811532331518 113650029442176930) (.w4 147430067643548094 1619127511454815 121389028122889490 3734935887615070)) (.seq (.w4 90001634739946266 145597559568141118 147567785669498086 144330965224984678) (.w4 15696243740709098 211744050439198262 241717660807270670 177401161093389015))) (.seq (.seq (.w4 100981331978684902 130963201652623942 222577362408771214 222615535987133574) (.w4 150802914060867349 103097032822950354 100280874441968478 147707990582168374)) (.seq (.w4 114213048227532954 131522565262741502 78006814234445782 82827476008241186) (.seq (.w4 217653461530775926 97324979162646958 108159454966123122 50878605706069750) (.w4 102675065171020242 177406370888223602 149538089083145014 235527672268263586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70583232803179742 92256299235739906 78503977118011034 117730613657669037) (.w4 90009327065831362 131521998325484350 88456205628706494 150385073767912346)) (.seq (.w4 94226812986135898 147567944590758010 115901898087796838 131522565261036702) (.w4 100318287795128278 108585399862891009 88034170248563678 233137909422820014))) (.seq (.seq (.w4 131662796039850574 147427086843321086 152071432595116134 113652709608852654) (.w4 70583864160357546 96302687878318338 149677228796875534 217830461468250274)) (.seq (.w4 108722976255317985 215085235330814114 50598380602201406 256779299323054526) (.w4 204987847785123086 58479186013132614 147567768500372906 113650098274111602)))) (.seq (.seq (.seq (.w4 144052238975438498 131522664045416674 121106380576951175 122936874229630366) (.w4 116044581221243490 81137316085436518 144052239025901218 90462501817749730)) (.seq (.w4 193167603827939373 50737417246149058 89582149463508382 90427003946602770) (.w4 147427086976354934 114072130317390050 90461496811523150 193870689903645793))) (.seq (.seq (.w4 62701710111478326 149960357382915982 250445425125689602 236232601009426807) (.w4 93804497458367154 157275687337134014 114213035340664926 153617122569165350)) (.seq (.w4 101264636604516982 253083133214656330 116323105414644046 178211081473297666) (.seq (.w4 230604385590903606 164559545001248802 151085303909122198 6968741226810706) (.w4 351863058662170 144330737489347706 114216174931087594 256356081870114482)))))) (.seq (.seq (.seq (.seq (.w4 114632941501093430 186976133531110566 154887947512255586 70019990823045810) (.w4 88032851656511758 70581854075818550 103516986188830086 97463526118851998)) (.seq (.w4 63690355729827242 147566793539656118 147708566127448230 250444836661170298) (.w4 235527667936860342 10876977956063862 249316772009805158 117871411038454098))) (.seq (.seq (.w4 209069015880633726 97463650697941298 63690355729827242 65661861799988914) (.w4 231586627401489414 149960365972852834 247352241299852462 114071202606026846)) (.seq (.w4 148410157585075278 90427850001156726 256395312135342886 214556983303411745) (.seq (.w4 256356876404201726 115901829366222970 70583864160357546 222583980812470530) (.w4 256782627872218231 147708514701478202 70583297227690094 46485748659981966))))) (.seq (.seq (.seq (.w4 45389251062728038 209350512301639034 53275021521392686 256779453966125642) (.w4 122796935443188890 105769623501609002 87752686675626906 207941183133648430)) (.seq (.w4 207098905858739862 223566093860278462 147708561864593514 247350712211673242) (.w4 152915943419481262 110834253256658142 153617444654223002 235704504644209162))) (.seq (.seq (.w4 53275021503694773 217656923252394570 52708145794848830 87892264486635458) (.w4 50737421560121234 153476943406369258 150099621621074714 90428524463856170)) (.seq (.w4 250444514529970978 148130709904890038 114213035340664926 112945848155311274) (.seq (.w4 203021663234726071 144048304819735918 210895283252398883 9078300459729662) (.w4 351858763694874 39055874974224370 200203520568790106 199595978))))))))
def a2 : List (Nat × Nat) := [(69,79758872670418250580747710657167491145),(1255,3212299992747485374604925547955089122884402248751985827882),(1303,52176113703602700777452739962861772829),(1547,91721924634957768609816566066983362633),(1117,737774711912454091402256787042509230596140),(1581,626455997006279907517651296315),(712,61661046674115745767039035),(1522,17294912041357355476774441198922981543736782481700801511847222189906213562577337320172596991663218699)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100423265417107401 149960365972719874 113649058894385158 200062379218242638) (.w4 94228277634210678 117588042035694370 61856009583661282 32725007365642422)) (.seq (.w4 214312518200400494 117026724188723637 40186989040963626 70383784761198) (.w4 29067890021040926 214280468929904690 117589721419416482 147708497541274222))) (.seq (.seq (.w4 144330935160213666 110834240373854442 200062379171318898 94228277634210678) (.w4 61293063873432354 188067009098750134 94651589563714470 231589453483543362)) (.seq (.w4 235527672268132506 50458403325545694 149960481939458782 50739221159545866) (.w4 199535077526542370 163754718502518885 114915215226110570 200062997731021054)))) (.seq (.seq (.seq (.w4 211078691192511350 235946409973585769 144332404034962546 69280789338984682) (.w4 189930577176367398 52708966147626290 50738503889651650 90427339016574502)) (.seq (.w4 250442839444232046 112945302725398626 147428624471493746 61717002946547834) (.w4 122940408928733758 61855979503948002 152496617160509134 22169913782669414))) (.seq (.seq (.w4 240452737074138506 50455937993739098 69737549406471582 100419734984396958) (.w4 121949710231964059 115900442178295542 240488247774088270 240597159514277777)) (.seq (.w4 240451538660038418 2888848794126746 9077682011963482 65658481498718218) (.seq (.w4 100422286164560702 211039306270836994 118435284493735290 147569795742766746) (.w4 144330965226950758 113650179880980714 132365491245747278 148412180679300662)))))) (.seq (.seq (.seq (.seq (.w4 61855979503946358 214312024247305934 114776032431643793 152070552109783926) (.w4 81138226681778375 151086321657125838 222018075923251262 147710533229415762)) (.seq (.w4 152352735775232166 132365491245747358 148412180679300662 61855979503946358) (.w4 214312024247305934 50743206812519897 82826333408397762 5137105275786358))) (.seq (.seq (.w4 164170540036981038 211458104289858502 70582326667843434 8937253600690610) (.w4 36240236112445846 70375186963406 3448177989851646 119703137510948926)) (.seq (.w4 144611478099135922 132366668050143178 61715259159676606 147566703459110002) (.w4 144049490243162214 152915939132116998 147430067643554342 131522565261036766)))) (.seq (.seq (.seq (.w4 185568930509134007 61861343871699678 492699553041686 26958373724298190) (.w4 92253911125917762 121531350325596430 147285782448639490 113649917887582374)) (.seq (.w4 204139956762643534 235527667971201206 234156495459784246 147569903098205909) (.w4 147710223983251550 92958998916172970 90008174893698714 81138226687580598))) (.seq (.seq (.w4 149960365972852834 94228277600128222 217200347793132114 125752792191142850) (.w4 114773704693841986 1478969976488962 166704411988131854 250442414242468958)) (.seq (.w4 144330935157987906 7532923935592682 116042558357575222 204147563248944034) (.seq (.w4 235527667971201206 36103607956377722 492626343827542 183456403486086678) (.w4 144330797583237946 247352241087516906 256782812471955550 115335743079682150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 24559574376056102 212866273733580302 45107784677265990 116319875601596586) (.w4 11751591015677954 40041045982252146 200203520568788054 81138226711694526)) (.seq (.w4 2324984113077198 132367174878036422 149819559765674614 144189042327621798) (.w4 152493718076854278 113649058894909686 200058569600339022 32725007380454262))) (.seq (.seq (.w4 222582567923161710 132405979904282726 87189526248360293 85395952210086334) (.w4 222721656045246229 85358830810894602 219206281083291646 203017660268478530)) (.seq (.w4 238061002784050866 149960365974559874 247352241214655662 110834240373854302) (.w4 222582567788285594 132405979904282726 352696300411305 231587039770117234)))) (.seq (.seq (.seq (.w4 149819564059856098 152352735863967910 108544723229019358 90009095102597994) (.w4 48629880179886906 189504323022553186 96342071525838202 217370599191022646)) (.seq (.w4 94649364908544214 100417132210362990 147989972383893762 149960365974556790) (.w4 111960054415298566 121107424223887574 120260254696804578 235527667971200682))) (.seq (.seq (.w4 148412180679300662 131523578879740534 207378173043704679 217232017855414842) (.w4 147567884570264994 152634455557869734 153618982406131962 152070552194060410)) (.seq (.w4 242709063740099950 247350634949050434 46660981237190758 200203520365495410) (.seq (.w4 238059349384301758 30618046837627046 120263875354230850 152074000969305458) (.w4 131523832304570366 147710786709815510 247352241299852458 2325734672535646)))))) (.seq (.seq (.seq (.seq (.w4 11048298911176366 200062997731672166 147710224016284534 147282602988771878) (.w4 13299699117921790 92256818969382074 99858095092339562 144049391463763134)) (.seq (.w4 91130266053710058 50457230750582182 247352241095116398 32724071045599326) (.w4 111960213241267614 235527667971200682 185706584174172342 61294588667954790))) (.seq (.seq (.w4 234119691792615686 148977869751422618 217374889932691446 149678822277323738) (.w4 113649058892157090 222582567788285006 50743052286103654 51020605952689782)) (.seq (.w4 57915016292533886 61294588667954790 234119691792615686 207067686703795866) (.seq (.w4 149538265246798010 50879318710488238 111820446415128186 94369006471022286) (.w4 2329574348131994 200063135145856286 242673201840069494 131804495619358786))))) (.seq (.seq (.seq (.w4 147430067643551970 235527667971200682 191902654416978711 204144230366249750) (.w4 235527667971201206 57633773202639558 81277770087600234 207099227849691250)) (.seq (.w4 30054838120061438 192459372200529042 20906803490914318 165863148121036862) (.w4 92816861079339074 131804495545961742 52289751742089742 185710771897305894))) (.seq (.seq (.w4 91130365023817850 68329972656703994 58337456349709722 61294056030013030) (.w4 204139956858195050 147567768509946038 149819564061823090 200065527459025122)) (.seq (.w4 115901335444855670 62419302159715486 147568318311897150 81699707664142438) (.seq (.w4 50878833338288022 218397040622896762 496100977083645 49751511944336574) (.w4 112241602427031206 58168670 0 0))))))))
def a3 : List (Nat × Nat) := [(1417,189338635851944033535179964128636562010779186545975369),(642,14250912250744473695035106359447910179770460217356),(1461,348491351178547363729582846009598146650185),(1680,42208120823414556478087968257534468169),(1557,32070607214614658894338841462769426446),(606,740496970868037154813301015478363319681086),(1473,38883833768044018541924099143514710044),(94,47500743595891759320555972834977137755402671439884),(1471,9334971341734426075209),(1533,628926133654117761308936216607),(197,62266800937073012107714605),(1581,9334921776847408144443),(1551,2821370977570445174431927632358607361780613164),(443,284476292033540248212061676103759321814526055133803727512073627746415412896109246495273612923453443424264)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70444105879457229 153059567129003866 152915943419482114 62982111383850206) (.w4 131802442451192850 90567406410203770 52291662877494054 58337241638835458)) (.seq (.w4 185707511906372218 66256813588681894 496100977083645 49751511944336574) (.w4 192461970789568166 153059567129005518 152915943419482114 152070878512746138))) (.seq (.seq (.w4 210195189618150518 163749581688999594 200762029289576718 192463830466233130) (.w4 22313555607750530 92821121863323294 187959762678648430 90570348462936338)) (.seq (.w4 75788947894770678 62982768460499986 50878159013087126 58337473536136350) (.w4 100421873789503762 147990036841307086 153055504094007458 247352241222651902)))) (.seq (.seq (.seq (.w4 94367954236280926 125715847891979930 189928829195326150 93102540946740206) (.w4 53834131636554270 185704668562524102 149678822193432174 247350707914739806)) (.seq (.w4 131804100383542446 49616910743474402 122941100361319290 125752345445728318) (.w4 198232341008292926 149678839456663406 247352241218326630 152070878510649438))) (.seq (.seq (.w4 103092909672662895 245943500598740918 125755558087693590 117593934778013098) (.w4 58057205453362690 110692867283682718 147567768466034334 147708493146558578)) (.seq (.w4 114212880814641318 148411695205518494 129975092796656774 17629413954490594) (.seq (.w4 222154647221503302 125751121362223490 111260747816572330 57633764675094798) (.w4 173179023516046850 147848749562268238 114212880721842290 112805110651620458)))))) (.seq (.seq (.seq (.seq (.w4 147430067643548094 198264810888040098 215546243022258605 131805307377225166) (.w4 31320968676217058 185425667486325062 44126199805971774 152634477004652646)) (.seq (.w4 230461152718425754 129978833783165030 152070878508685494 71323221432669750) (.w4 112801636096218621 132083647009429519 187961330291120290 89863199210014742))) (.seq (.seq (.w4 50878159013087262 57774519288268398 216665369831870606 125753324566678950) (.w4 111541492532059198 147989976711762026 111819402826288302 15695672490396282)) (.seq (.w4 131805157053371958 68332691429720878 91094515919952054 58341356216976806) (.w4 144047656389641670 71289586288135834 66922262808694030 129973155825257082)))) (.seq (.seq (.seq (.w4 37332662324236514 198935938041709622 27237791475237666 156715559251414246) (.w4 38352307769902142 221878777163088370 51018883640134342 58478198105772354)) (.seq (.w4 57776757073845070 148975190625159958 129971944584318146 149678839456665250) (.w4 152071432595116134 144330694636539054 235528853386760426 94367898399608030))) (.seq (.seq (.w4 15695672506125978 247352241287792534 105906734944981086 149395891222288418) (.w4 147708514619428970 90536161612467306 58341356180015646 111820455089079914)) (.seq (.w4 203577814293055467 31033567727522398 27943274360671398 211116973294822) (.seq (.w4 145598616100078706 153056534882489914 152352976286191618 200058818691797234) (.w4 50456200041405302 50742498235975278 147567764246955638 186301909514521802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49612904638517617 94653456742321382 161640503663433219 3871485713913842) (.w4 28358618936573974 31319410502206242 144611366351868274 152067730213901486)) (.seq (.w4 235528844796432638 247352241095117982 97042511953858654 203406540562564510) (.w4 3032438140769010 125467477405532262 130258478990431742 115199318729624842))) (.seq (.seq (.w4 152634455565996258 247352241095118490 58337241639620702 58196499973082302) (.w4 186305753621139578 190491933658257393 117449404832879214 152634477035589790)) (.seq (.w4 161676203481045542 254524265254161693 41870667804115758 352696275370490) (.w4 200203520336397426 152211998279536638 15695672475848938 114775920962377270)))) (.seq (.seq (.seq (.w4 493901951570419 160089749997161610 245801092329049274 28641034530524234) (.w4 130256142631637362 186270998745124954 97045131904882178 73115841851100006)) (.seq (.w4 58196504112727458 147708497356457586 148411149798674658 222578423055191174) (.w4 52007001155900982 221874825931721818 131522062705953342 185428342198996990))) (.seq (.seq (.w4 13019482652214658 42011577146737122 492604835168766 114213791143494438) (.w4 115901335441969150 200058818691009694 21466905960192886 68752278637350166)) (.seq (.w4 106048783632898578 91975313949529582 50878159013349222 97322947553068446) (.seq (.w4 110411448164879046 148412257895911522 94371257044111630 130257864936162475) (.w4 254523758454018907 200203520336397426 152352976286191618 59046877640168623)))))) (.seq (.seq (.seq (.seq (.w4 181059919186693306 198932678194565558 633363829425206 147564113412816910) (.w4 200062911827611762 161676203532426102 116604601945625197 254528126416788542)) (.seq (.w4 50738830282527218 186269568545134626 70903503324222 144049327037290070) (.w4 152352976286191618 94367898401708582 200058818691010202 165406667170585462))) (.seq (.seq (.w4 148132415059331414 228597752198008934 101267255587864790 53411695916025250) (.w4 204144612472981846 218639590350722710 126741296029306978 148831176145834482)) (.seq (.w4 147430067643548094 111256457131789446 221874237516744682 148409766739642942) (.seq (.w4 147846962806458638 131522062781582442 59604127187179702 50742073031068858) (.w4 217373919278859302 38213730641576962 37929940805817878 633363832177698))))) (.seq (.seq (.seq (.w4 218636545032257550 147989976711238130 152352735767892130 174307908479031846) (.w4 200058818724562090 113648964400520054 147846962806459554 71286933161577578)) (.seq (.w4 92260194681294846 131522062707263342 50742497205917878 59044180341492542) (.w4 195138538529163910 118156884731428926 42015459741604522 148832125224946850))) (.seq (.seq (.w4 221874237448981594 112801575867976254 148130709904885654 152071265089687654) (.w4 147430067643551742 94367898501057694 38177087185292954 219909964154995790)) (.seq (.w4 254383665390884266 152071265089427098 200065527459155966 50004632548612982) (.seq (.w4 117024009726401166 111256513029015822 58196491345663098 159668228965990686) (.w4 114772523615326386 145596301193583010 75992298 0))))))))
def a4 : List (Nat × Nat) := [(485,5131957243174322629923111159947308),(1531,2297205449626081569817561167266600031457984524),(1539,705084008051289275975212435555444725137420),(369,71334740847979798650298441),(1576,626469296850714336143307153555),(506,4787193422950786293065706827251788),(241,653379533488228459036129581493546950328385),(1408,1188499516070031422089340387485),(298,2843689415956714788126017559922671702135431210),(1323,2576148302031946947732827030175755),(475,626459623230322918395006754875),(1778,11048968114002040922546718730363490911470574734357939418808348),(579,5936597706411858672139454581466354004626300545892335153433140313923569549769571933481298588284147348563951215814843838716876264560168494751747767523457777217770486143498977291)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40181710495095485 640072569258026 35255911258325006 198932545021214902) (.w4 166703557130519330 31173583685360694 147708497445198794 114213048227532954)) (.seq (.w4 152352735767891966 147430067643554342 111822727094930654 61153859770059386) (.w4 131521225181693614 2189193225143086 152069345210994086 61154937898997302))) (.seq (.seq (.w4 81596572583265966 229058089921478753 117449177098027070 147430067643549966) (.w4 60167142539598006 90531879514343278 58341356180015646 250445425160685006)) (.seq (.w4 131522062777780494 70474142353679 131659987155485306 129974659055815998) (.w4 200062980495182414 113649535631170422 50879383116092531 100421873795142814)))) (.seq (.seq (.seq (.w4 254390842308365402 247352241214656610 73152323307507806 634420392038837) (.w4 254106622640592406 58200627467453230 73116713848210850 114771423936971838)) (.seq (.w4 147708497541797438 144189952860688546 115904509430272006 148410561350405278) (.w4 60874583754343290 112101423178909358 200058569685141358 159492991125232502))) (.seq (.seq (.w4 38350984939766838 166703557130655254 28646218709539894 144330694636540066) (.w4 31317559564505322 147430067643547862 251851288127378267 185986186496251038)) (.seq (.w4 2185019677023182 144049460111937526 115901820869219894 184157492534381674) (.seq (.w4 131521049087379138 73155102125788274 185710801776216605 144050495179654778) (.w4 48624906552970906 185992233961985622 147706225378924186 147430067643551970)))))) (.seq (.seq (.seq (.seq (.w4 60167134016768270 66924096776898250 1626311983339702 7530454440156306) (.w4 117449177269731390 184157492514590318 247352241222127714 61153859839135838)) (.seq (.w4 131521225181693614 3449552401634419 7537098727431222 117871411209634678) (.w4 60170896359362166 152068898529281738 131523682076661302 239431695602486430))) (.seq (.seq (.w4 145594033599484762 28083199863620726 15693104214119042 152634455557869670) (.w4 31177749691829406 147430067643547862 188522446412747891 89019779346665738)) (.seq (.w4 58337473529578922 116039641901368938 148130718580151946 149960365974556774) (.w4 94367898401705134 81702508011392666 124203657638348227 58054881935951262)))) (.seq (.seq (.seq (.w4 150946477594055558 223564895427298530 200343317458649090 149538089083149458) (.w4 152634206457892014 131100984137816614 111961312832982658 111536952757126006)) (.seq (.w4 147430067643547710 256673462622421346 153481027977549189 50878159049002002) (.w4 3415374154237566 119141274179143014 57633756032339034 256638819470739726))) (.seq (.seq (.w4 51865168222552418 111962292184615186 114213035341058154 115901820869219894) (.w4 131522062747765918 222578380211818126 150102369436798974 108722976220058862)) (.seq (.w4 50878159068924386 57633781799913742 149819619894956138 111819471510245542) (.seq (.w4 202981910099331706 203159918221401150 147427039642715798 131100455906775142) (.w4 144048807323175558 186236635771113698 130959636899238702 57780240233862466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50456157003254466 81705754899191022 94788534605515938 130678720216763810) (.w4 111818814336208526 147708514619428970 247352241214656738 222579806142533726)) (.seq (.w4 186696084524533615 14990258464951438 162768108687135790 53131230090167846) (.w4 147852039593203286 200063010612121702 94790699306654582 131523823714373250))) (.seq (.seq (.w4 96900013494699442 88598932722096314 114211888622405018 24283299640348826) (.w4 27092909261783526 27662366090920438 3588808100741798 168956009765077090)) (.seq (.w4 166529350036425886 59466556006925782 148130709930575546 144048807331303534) (.w4 114214667523920098 108162598984520211 172195441638575062 2327359142825142)))) (.seq (.seq (.seq (.w4 37933720242294178 150662859309776938 130962303851364370 166704411829147858) (.w4 254526576033469230 203017368326570874 15692283691080342 149819564059859918)) (.seq (.w4 144330694608752806 115901335449440486 152070844167163038 7254773261992754) (.w4 200062735658454382 188349712450919286 50598376307234110 188945577918006682))) (.seq (.seq (.w4 70724584573832266 145596765193047230 11049119273517350 238901892926079138) (.w4 149819619894696942 144330694608752806 113649058894385382 130677818188432246)) (.seq (.w4 239468377759617250 35254880557014146 8796460249582774 28784563961528322) (.seq (.w4 144048510862823054 188979761697723958 106507477342166161 215467782116405) (.w4 199920851585799418 256780635116082710 147707741399090038 131101619839504386)))))) (.seq (.seq (.seq (.seq (.w4 7254773261992754 200062735658454382 188983030074776438 72272533751139977) (.w4 55522620797553806 59321708234735630 53130250923873310 239471031956083578)) (.seq (.w4 111257346217546202 114212988096024690 147430067643551982 144048807330909850) (.w4 41311848546668770 144330690396230530 188348131799272638 50598380602201406))) (.seq (.seq (.w4 124203657517669038 175854985676263050 111534852667413038 149537122766885550) (.w4 153055504092041378 200065527467020526 115901335444855670 129831211450698910)) (.seq (.w4 112803139286407350 3453834562575426 150945554064540830 130679265612994770) (.seq (.w4 223111438287310846 130963141463968326 12885290792979954 131385753369381986) (.w4 36099193784179374 1478969879105578 28077234156011534 181199518590238726))))) (.seq (.seq (.seq (.w4 147570706316598254 144329779813617766 130678758822449386 200058560914723042) (.w4 188945376096492406 129832375377402946 226066925535303862 130957751206351758)) (.seq (.w4 186128508859387538 91975313897098266 51020575926979078 160658760049558950) (.w4 12879294863836838 53416785380183106 125612217932123702 113927943893091182))) (.seq (.seq (.w4 247352241218064482 94790699277291614 131523823714373250 226133363341560859) (.w4 158123483864437929 169380374042972330 50455942328027654 59322674762941854)) (.seq (.w4 203019180715607706 227081567611984534 3449337668505074 74751773180366) (.seq (.w4 173603018565819054 254527190282865286 131100958401039726 149538097673212018) (.w4 152634202126749922 237080826 0 0))))))))
def a5 : List (Nat × Nat) := [(1238,20097286790956055030609219302848279455669734858780),(1321,76472195966004852958584905),(579,1022615853037222853110836822204),(760,626459322032016294403816710217),(1339,10912441494663083579377128516722718),(475,9334759647260822806587),(399,128719931191373248892349710860585144704934163276505100),(756,172882385375546097955268920374285027196939),(1440,1240307305783579056818934151343841679933058254392744369129700500717579),(1606,10035357574606062993420),(1808,2821350555643561173462366134656677192631861259)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147430067694278197 66927468311678618 151647390481030211 148130894539064806) (.w4 247350712209969254 148412330907209954 188979276192483922 93245099436609953)) (.seq (.w4 55663371056252314 149678822256219422 131522058490286242 154460946329933087) (.w4 175430900761036450 92958702521223814 149960310138278002 173638889993080830))) (.seq (.seq (.w4 249601507025947929 50598676954946590 157417679001028274 151647390428763306) (.w4 153617783979181550 148131504445656314 247350712209969254 148412330907209954)) (.seq (.w4 109039433684945526 31314312361085905 63404852070750895 91270376534508970) (.w4 53273767327894334 122094459340392410 109008518502354162 15692717445553102)))) (.seq (.seq (.seq (.w4 152071432593149058 200062989133615102 148414474067316830 28784830252649078) (.w4 71444639452386 109043917537483546 174166256290565521 169244202163046102)) (.seq (.w4 202737070111131610 112804161424528642 94227285493615790 7248859126371862) (.w4 41588123367314998 31321540779902178 68191326841668750 217370599185253938))) (.seq (.seq (.w4 97884462944686178 152070607964934322 145596434486464634 144330943840846966) (.w4 81810999976595558 100139793375234094 1764602460703818 106755224149367758)) (.seq (.w4 217370599201507614 149819564059856294 113649058894123174 94228277559236790) (.seq (.w4 116038937592273986 114778871374610930 28077143996698666 31318590323627038) (.w4 240348850369665910 225819667462685965 198796149844548534 152211993984832650)))))) (.seq (.seq (.seq (.seq (.w4 28077143996698666 173289834826371306 183598927793817302 116182080341350838) (.w4 81844912036577998 250449161714466938 152211079161516126 92959986647240942)) (.seq (.w4 82123633738845850 106755224016848286 149819559829898658 97884462993181922) (.w4 114775950939852978 28077143996698666 147708398659771254 253260994227179686))) (.seq (.seq (.w4 231585416212712774 154462939055199226 100421972680446242 90989915312950406) (.w4 147569890164804298 144049395758862438 94228277604850214 13722100539919586)) (.seq (.w4 145596434282250738 247346992630924406 131522019828371690 73678571811340630) (.w4 213434240253630470 50597628981480450 131663298441450258 111398083580598462)))) (.seq (.seq (.seq (.w4 160518460610386826 92964444726564402 149960365974687842 115901721960976610) (.w4 94225790918134942 198935981113285698 8796314239832706 5707317899232482)) (.seq (.w4 212594481365306 40184996176010222 109006714527744014 247347091552015926) (.w4 81805064326549738 166147208673560622 117732748120361758 102529766479695098))) (.seq (.seq (.w4 50743219914607626 116603824655898162 147708497344793870 144190197671858338) (.w4 66927468309581022 131526950404165754 7248859126369506 11055342456734946)) (.seq (.w4 114779099008009578 28077143996698666 147428624449737758 144330943840846714) (.seq (.w4 176421994463004011 144052462403780658 147428624567570682 52709498783861366) (.w4 82123453423749834 50458893051037090 117590859617733342 145596434387636450))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147708398659771254 174447717115465894 116327263151787262 53411678674028210) (.w4 112804161564773626 50739173879907606 147566845074020386 152071372463607922)) (.seq (.w4 94228277559233758 166709626015652930 17522012728001330 71710960190442) (.w4 145596434287631130 181200373103920246 31318590323624986 111961076617517942))) (.seq (.seq (.w4 105906778056131946 148130709930580002 190176430761906278 200061782206912130) (.w4 160514642512124790 131526950454627518 131944365464131203 12738252424547646)) (.seq (.w4 195415074208287590 19781393255303966 181064162667335326 245944948034568242) (.w4 92958960191607634 36100654073584302 40181805044010174 14426174524948522)))) (.seq (.seq (.seq (.w4 181199522726084682 149678822240623598 114213112652173414 94228277704200430) (.w4 166709626015652930 7248859105530090 17522236196853302 71710960190442)) (.seq (.w4 109043917537483546 51723022045747869 108159459366210542 220607557133732822) (.w4 110692867282376114 245942778958647610 147708493146559314 114213112652173474))) (.seq (.seq (.w4 131522058486877406 110693145427020582 119564225270025175 59043918349144918) (.w4 123219474336912114 91834340091038678 92260057241159570 114772660958992510)) (.seq (.w4 493807460618282 111394578972738710 225958459328627310 226102559908502478) (.seq (.w4 168955747916386862 109004588731929978 198932545022919838 31321540935090178) (.w4 147708514619428066 144049490250240110 152634459860307974 148411149764726426)))))) (.seq (.seq (.seq (.seq (.w4 247352241087257666 226625868176887902 133071141497932866 163720669168865378) (.w4 185850611603541134 153056659386731310 147430067643551986 92256488181140702)) (.seq (.w4 100984818531798682 123641742636552914 152074640899250326 131521998312640634) (.w4 70442207657499731 122093492920847766 50737997058871730 184296769848414818))) (.seq (.seq (.w4 113927939778874558 244110541513625642 774066936677482 3448195169714178) (.w4 255090213095545110 144330810604458082 256780076669800682 147708647856346490)) (.seq (.w4 188066094386577774 51020081968125150 59744891465303462 125751842879637130) (.w4 111399346407411370 256775940732164886 247350652079902834 131523578873450722)))) (.seq (.seq (.seq (.w4 254528276795952350 253260680714226714 60311487804414662 96759727013432434) (.w4 108441200499692142 217373639984614110 6404782068927678 244110030398357518)) (.seq (.w4 226661291995502674 114213048227270754 200065527466758150 94228277634210678) (.w4 240875099788479270 92258111675240550 131523823807433998 254665049065102402))) (.seq (.seq (.w4 11053916626816142 100698117465374882 251571853175750662 15981498148657798) (.w4 100418240335907978 109005692523711106 131523823689730622 166709625904372802)) (.seq (.w4 7252385281147766 116608673471595498 200059218245129334 61965704244170846) (.seq (.w4 62138541104105034 22874666211183306 114778351897609438 117727937701156898) (.w4 43986488911534238 12040719623586974 94648776441662706 171674690))))))))
def a6 : List (Nat × Nat) := [(1808,9334971316443309219899),(1342,4827726054808676690307306352361545),(1233,42040993689042026891086906388524900398),(325,2170238195629873350941598628797158501037597862420281532432),(1140,70730573176177144559198353),(757,10060701633917669277630650194985072),(774,5131813622483318810828430402609181),(1812,1551040401873229345945024731498771270061970925894106333201),(1733,344394502861269349175240074081551371182097),(239,6110752670930158402906631411006011533320519712),(1309,78505692165716064604914845068934212268603770791200349118629359899038997087245496946070709102285702949343853300285451)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 243975787072130317 152071363873541254 200065527467282674 222579874876824438) (.w4 254526623309432686 244006946915028634 17521832370046229 251153802533602078)) (.seq (.w4 28788583922860918 250442414230013502 147428624354974486 45780493651347310) (.w4 70383792882806 31039301526291230 184299299592801530 56231977543994434))) (.seq (.seq (.w4 243976078972878898 131523823717781602 7255748236871534 28785315577271862) (.w4 97186736023243802 196965875244403330 147708497451620386 56263824704737402)) (.seq (.w4 195420202468838233 132086150925453962 112100955022888358 112386660522722274) (.w4 219483620066656778 111398856771830322 176417944232853530 19069974806728746)))) (.seq (.seq (.seq (.w4 211121267343770 254109212664857374 147708561864069762 144329779815977126) (.w4 222579806162063594 109002063058767994 131526628280437858 250442414230019138)) (.seq (.w4 13726404323251766 231408176828056050 174025273802557430 122938227022302878) (.w4 149960301548081310 148411695224000738 196969693537012859 114774851434648958))) (.seq (.seq (.w4 149538089081312150 152352735739976566 250446889693813286 33848106847210619) (.w4 181063200597672166 27097101327078946 1337089925907114 351863048700698)) (.seq (.w4 112380106407478390 18369719035298670 152071359449334258 254525790053404910) (.seq (.w4 111537786000572622 250442414230018838 18405925811066422 27661090681328301) (.w4 250442921021603910 247352241222521058 18408872032145502 93245099437003169)))))) (.seq (.seq (.seq (.seq (.w4 97041468238005670 132085029879748498 18369684880166310 152071428300017762) (.w4 131526950404168230 8198520490888218 143626977165381650 351858763700870)) (.seq (.w4 28781037596771446 128109145294045526 8379620967647578 147850287291632826) (.w4 7252380985921546 70637183893846 211443414277090 200059291047500782))) (.seq (.seq (.w4 181312743636930654 142919170911571986 255375472034782186 155447908287712926) (.w4 213433711865041214 149678822276796074 152071432595116134 222580982975368366)) (.seq (.w4 92960437598621818 12040822825229078 5703370857054338 16262857159278906) (.w4 70637266473002 28785903942704098 144330943672811726 147428624365323126)))) (.seq (.seq (.seq (.w4 241157570255231862 88597897666173982 96336350762698454 97886232513940322) (.w4 50743657873083010 217376749727453362 112804161610125582 149960357382918242)) (.seq (.w4 94228277716257966 131526628280437786 114771617185995842 70637266473002) (.w4 31178441244744674 66921236212941618 152355879686968886 6128142250250246))) (.seq (.seq (.w4 152211993984833090 236653931925704942 107598347573859646 149536079072007558) (.w4 108441110366326946 50739122361272882 50457544366299170 148412369567550174)) (.seq (.w4 133035395583774822 184441200894348114 185005495191407718 102528800112839826) (.seq (.w4 217373639984614110 149538089083146510 114212880814641318 148414869232881666) (.w4 250446374261820022 189927386019695603 50598273189349842 131663758086968590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115619130309415762 34835979482367374 2327702809936870 176419967263640670) (.w4 250442414421250826 5700205434706922 251575551142330382 145596434264556546)) (.seq (.w4 17522893236275802 198932579384885638 31181018195099650 243971272906965334) (.w4 147844952734895130 149960301550178402 152352735739973858 147430067643554342))) (.seq (.seq (.w4 222579806127984282 109044136689862510 120260787479712413 225813607268555666) (.w4 112099288633383330 121811261949282994 174304927870553274 36105799576916410)) (.seq (.w4 5982500884384958 14566920640201030 28077990068289554 147708497316748342) (.w4 113650179845329058 66924371618238586 152353418718679266 4574198181335046)))) (.seq (.seq (.seq (.w4 38352131693281462 147428624582115330 144189093944957814 109005198615186038) (.w4 12462106617810942 177121524268600418 1478969976488962 2329553780277262)) (.seq (.w4 144049228253036998 144330943765747222 3448130748744566 147428624582115330) (.w4 22311888190020470 250584778424418658 252273573587913842 121386141895296458))) (.seq (.seq (.w4 116041428638963870 152634477035851874 92257922825524790 250446374316871026) (.w4 169806412410490202 55803958220884502 148412189176301102 145594033511242707)) (.seq (.w4 492600574018614 144330866327225122 147430067643551978 37789375017944119) (.seq (.w4 143904577946849322 121814397207905030 38217982816884894 76439683662914) (.w4 144049391558267522 235528836199157762 94225790816685278 31176680245369922)))))) (.seq (.seq (.seq (.seq (.w4 147430067643547862 34270332226149347 26959082521040418 38211368536313846) (.w4 37648457149121194 351858763694874 145594123594302582 144189952858592826)) (.seq (.w4 113652709616586758 247352241087513462 167091733053902942 144330694536533554) (.w4 34130246609899754 167125769612761358 191333906156686542 108441492623527298))) (.seq (.seq (.w4 50739410150689862 37650780883327414 149819564059856262 152915943515426982) (.w4 94228277602749662 66924002277920410 100419670451622114 254531412086430670)) (.seq (.w4 96758752140362799 97180775617596082 150379554734541834 149538089083148322) (.seq (.w4 148414869204832422 131521998362184310 187820106501294886 91974983192745454) (.w4 108580524946950686 174446863546780654 100417346948106882 113787133567507406))))) (.seq (.seq (.seq (.w4 147427022429690850 92256299205464062 152068898526399858 165972348822949530) (.w4 3451030053391474 108156761995673658 195133156917450506 174447671008758726)) (.seq (.w4 221598818543274790 144474580307739438 94227285578813446 31036157471164990) (.w4 131522552480992602 251149709666750586 147567764250365298 238727114662546458))) (.seq (.seq (.w4 249880267533910030 111257350468868830 20624881990044786 147711645621622186) (.w4 92260611378843658 152070552099031686 3448130756611738 200059286924361730)) (.seq (.w4 231829891274444894 2047645192488634 37653404905963618 110415476771586930) (.seq (.w4 200062847402708194 94228277634210678 152070552109784130 66924002399030610) (.w4 2079299049260079 0 0 0))))))))
def a7 : List (Nat × Nat) := [(662,7200958606390121661655783313743883),(1424,688378083184789886585746415637),(774,626442092403792261200315113501),(1258,200106304788822990192810589842459628658716),(13,673473536477422785632187539464),(1780,992894410064829164630693781580),(269,6389323017909427130138684968656922),(1187,699662751974778552455499661118961084547103),(1239,42540427894170073211961049112311390281),(1784,626442092403792261200315113503),(267,631425890017526824996063158331),(14,9736190503063110775773284866457633)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116463237290858641 114778055480247714 235528694468252846 131523682076661302) (.w4 185808732493516146 53413581398018870 183174838400909946 247352241222652158)) (.seq (.w4 121107501476155486 2996262723719394 185565778053499994 98026433230084130) (.w4 97180779797087650 3310270971841218 147566810796592242 152634477035851870))) (.seq (.seq (.w4 92256299235744294 152070552099031686 121351001433378458 172481417908786050) (.w4 3308922495108794 3449410643893198 92256299235741694 254527761479175538)) (.seq (.w4 37650995663146322 174408995857435674 145599694362840254 71582259418710) (.w4 200062989133611066 94794465992973174 152070552221191506 37650995458412186)))) (.seq (.seq (.seq (.w4 26916108061051930 28499579777783330 198936883104389894 36663329089984074) (.w4 152352735655822098 248444280568089758 113083252852590026 247350643585915150)) (.seq (.w4 131523823693007422 162487113853144442 43985827489717142 121389796932386818) (.w4 2044239179746374 251149709464767878 147430067643550746 254525790055501466))) (.seq (.seq (.w4 47781113926552603 352696297259778 183035213234379314 29069363186959538) (.w4 152774948113285170 17522038596899066 236762841415484642 32727674506118638)) (.seq (.w4 3138636558044326 53413461127662706 147989989546988794 131521998361268478) (.seq (.w4 148412086100888062 152352838852481294 143204777557298798 27131650089096758) (.w4 112099000993780425 122660557509170834 144049327033615106 131523823701264958)))))) (.seq (.seq (.seq (.seq (.w4 147430067643547854 234964756576765263 26952060118177314 27937123950986574) (.w4 351858860427082 40183299704294894 151651573846574194 144190133245251626)) (.seq (.w4 152915939131985926 153619497688698522 3448289797148270 46515116479415454) (.w4 235953286313089998 247350634949054074 113507169181207754 84092489877230434))) (.seq (.seq (.w4 58900440679778214 124062988695442162 117453270395852438 147708493145117954) (.w4 152634202126749806 129975084380129910 130395325330690274 127826931761220634)) (.seq (.w4 68930709807892554 203295995671288529 118959056848620718 112099249986541418) (.seq (.w4 203439825486287702 22736940717381454 69036447608541482 152493584929066478) (.w4 8796314298945778 250445425028432526 130400483684060302 42299163793102390))))) (.seq (.seq (.seq (.w4 91833987900180370 147569890164803230 78321977876612510 97884462988726618) (.w4 240169900522279090 66924363050585154 254528276841564790 152070182741152014)) (.seq (.w4 115198210644056246 253084198255791174 179795772873179882 241442851556232722) (.w4 203299087991510274 112947724971872874 66781478057609970 68189016153197082))) (.seq (.seq (.w4 217373639984614110 100419648989760702 130400483707132174 116182166142130858) (.w4 149960357382918242 247352241214655662 148411149764726878 153617010909317750)) (.seq (.w4 152070182741150270 6411323291015350 190737490899174626 113084275019810518) (.seq (.w4 97887924687799706 185567096559310882 147708497385951522 114216020345032858) (.w4 148414869240352774 193060663384281358 114774198548764705 147570899646354690))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148411218510418022 28049313767426678 20061974998090994 32445881838404410) (.w4 231308292151377986 152634313794720874 94227216859336954 152070822692723778)) (.seq (.w4 66924002277654734 147430067643553974 98587952808919138 225679763300324459) (.w4 91803086739539170 114778643943721922 21750957901551250 147708497480063538))) (.seq (.seq (.w4 131523682076661302 43985105944252538 51693044301762170 189222246816090578) (.w4 203296927622962130 92256299231678566 125471484657340014 60311641262365646)) (.seq (.w4 97885888873040562 114778055470810530 94793615675819266 149960357382918242) (.w4 148411218595613870 153617010909317750 131523823701264958 183877357591403586)))) (.seq (.seq (.seq (.w4 22695297815350298 256781751764326962 183880587356999070 147430067643551846) (.w4 131526950404164830 66924363084009070 130396291626762894 40432456185875482)) (.seq (.w4 16959732951744534 15692283665783050 40497433570905222 109426728013470513) (.w4 109568723955944250 147708561817799574 96725024807260326 96903389377005130))) (.seq (.seq (.w4 130536908912264602 149537560835982714 94228277716257966 152070182741150270) (.w4 98594378163755190 103237383835128939 106051936016206938 94227285452458494)) (.seq (.w4 208474464564743530 7248034364457454 55241429284979971 104218388751258218) (.seq (.w4 251853199492324242 111257891664104902 253122808839209702 250445425212067346) (.w4 66782637682263298 163890353617046670 151651277419905486 112099138310183342)))))) (.seq (.seq (.seq (.seq (.w4 96901057209764542 67907532578556434 148271460278014050 144330690313785510) (.w4 148411149798805738 254526563184740982 200060382066573518 8796288580524918)) (.seq (.w4 129975084231230690 116039581922169058 115898853035805722 50211107766602966) (.w4 68752859473581737 109145261662734426 106048783593704186 185566967675947798))) (.seq (.seq (.w4 91552723417107498 94647492121790838 235528763187858658 92258111711939742) (.w4 222580978647633518 50211107832401562 42574282310620097 235530184874590662)) (.seq (.w4 122625064763591838 53270769391967362 129975578168073058 147428624354971874) (.seq (.w4 19211519721936442 247350578965446666 246612696164929770 101266620983607362) (.w4 92260611410433194 147428624354971290 148412309381781050 129975578203984142))))) (.seq (.seq (.seq (.w4 19211519721935074 247350578965446666 204532187146686698 204140214340354974) (.w4 152492579863074258 151649142867434022 152070822713299066 352430121488550)) (.seq (.w4 39899084404622450 144330943840849962 32582027972348667 152352838895862214) (.w4 147430067643551982 352430125551214 39899084404622450 117453270314550667))) (.seq (.seq (.w4 111395244648760814 92258854695146666 151647390470049434 149960481937625094) (.w4 129975719935810422 5283717251698914 152493713793417506 5982565173625150)) (.seq (.w4 199324491958779922 143629103029748534 27936612735193670 493313538457610) (.seq (.w4 250407999746671734 112662363228930874 147708493112349446 2329694573923486) (.w4 113366639042565586 159613694 0 0))))))))
def a8 : List (Nat × Nat) := [(1301,24848382651271380879233230224546870592942383530001),(23,3033249838184885477276564377395856569738182684),(774,76469981982884797509804091),(192,3033225329878835528625519156656910031613591595),(489,1084509830436277898411111874614),(700,10466359733134436607102880007659579),(1715,60485005770412537255289878096562954284),(287,3345277856518441993979300236696438629938208779),(741,89395775644820021024656124128697409662),(1306,10466349828102965049542394346283067),(320,47135167415871350895668870916245686690093247701003),(356,10466354781374279465581780411162683),(702,325344008138395796200501015794361729245238),(1264,345729723922106810295887244603766451358037681619034141),(1169,7200646626761207445499555321430030),(191,32428829510033807852072347562841399154604006154251),(1217,5065753555341779295628004486846221554829555808797183357034350543553702076053645565317035762648745440345806537163573509595072570748780555)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 256776546243778193 154745595146472862 85219343241120954 113649535553046458) (.w4 240173023042928846 153619497724089914 147708570458197614 352430009942334)) (.seq (.w4 152355879685260402 29069173015941126 178215728395521182 250449720072799030) (.w4 131522668264102154 120823355180912762 247352241287792494 27099350661042270))) (.seq (.seq (.w4 256776430309545642 169807139236548114 144048304907688910 7251994384996902) (.w4 147428624410545514 153619497724087062 222580978647633518 27944159024451750)) (.seq (.w4 247350578965446666 91937592257482986 58903846580194154 125473679293745798) (.w4 27095443314770850 90708607662492410 27938330663258582 40042862800207882)))) (.seq (.seq (.seq (.w4 147989989594304726 152352735863967910 120830901339623066 152070822713296750) (.w4 109007977359547050 53412769546143503 32581727251011222 147989976711761062)) (.seq (.w4 84092279287219103 148132415059331718 131526370633650278 231550920174931566) (.w4 225535297803717414 149819564059859466 148411149764726950 45952178514660542))) (.seq (.seq (.w4 28364971193339090 144189458876144138 247352241222389990 66924363030138974) (.w4 217370599156024222 240173027289795774 109005825564414054 208682524713098306)) (.seq (.w4 61578185225604405 241439870794927218 36104120045732990 49193823302649174) (.seq (.w4 775308179604514 28218731851612178 256782705256629022 94230936223551490) (.w4 66924362949134910 200058835804553714 32583694366481270 114778055378011806)))))) (.seq (.seq (.seq (.seq (.w4 152070822707662970 42297982662286402 109007977359547050 115617377842956046) (.w4 241119755073295466 210902769312795430 193443765902050562 166003451769718450)) (.seq (.w4 88595501092114898 97886232513938842 16261813622080930 183875059751259326) (.w4 149960301548210930 152493473264503982 94228277716259058 152070822656151822))) (.seq (.seq (.w4 120823355180912282 200065132250205210 8796198386211702 101967761322314483) (.w4 196686311661046898 253821690282970378 148132415059331718 149819572649922718)) (.seq (.w4 152493739640295590 129973886066561266 253859215440679138 53272221154611997) (.w4 152072527771500627 185882093737019966 108441492688671345 217376118180743214)))) (.seq (.seq (.seq (.w4 147708497395911466 148411218515923106 183911768880646774 41447669236569893) (.w4 185568153086925774 50738856081430562 106611772113356190 147570461466236010)) (.seq (.w4 115901726283731046 92256299235740830 7251994438864494 247352241142828394) (.w4 100135992135848030 236130088743800434 90852682483177137 50455933663382238))) (.seq (.seq (.w4 106613863762299746 152914766601588834 131521998362185850 105907735769221918) (.w4 154462462308456482 1759903756522234 147566707766660186 247352241214656614)) (.seq (.w4 120826009371873374 152070822656149358 130114863875165850 19316923814713526) (.seq (.w4 234544043039589618 151645642297638978 100982216872760786 149960301517933358) (.w4 247352241222389766 153617844158664798 100142469079961198 98590624361024586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109003227100676194 247458847744793666 50459648857802258 97182012501199134) (.w4 150379554734541834 149960301548214306 148414869240877054 110692850085595766)) (.seq (.w4 208472424462618266 7248459540792122 91271239854097023 22455272463209466) (.w4 164455257772852378 61576282571741706 247352241214918654 41590803397546078))) (.seq (.seq (.w4 100142469177480850 98590624361024586 129973112865620066 109008952386851042) (.w4 154881903382990950 52145445134075422 92256299231681490 145565374242163786)) (.seq (.w4 150378021446943862 50460885804581662 154743756989733546 144330870605157174) (.w4 148411149799198954 15695045445749366 29066790553982518 147710198341901262)))) (.seq (.seq (.seq (.w4 110693090697092226 98590581293387418 120830901343030894 212907428062628890) (.w4 50879670890204117 119000042633107142 1762034095168054 203296004389149646)) (.seq (.w4 100142469177479270 130111913333689418 254528388523821810 120827632961656374) (.w4 236129113641258010 41451637761447817 113084760195143122 8239274269547062))) (.seq (.seq (.w4 250442839418798906 144049322626325438 235528831904190466 247352241087253726) (.w4 41588462540623966 100142469177480850 98590624361024586 129973112865620066)) (.seq (.w4 109008952386851042 41452066203734118 190491693217811598 89864019695964958) (.seq (.w4 50596679741671898 1762180075031242 249883042202982306 203296004260823374) (.w4 110693090697092226 17523086554893938 147708561864065122 247352241214918654)))))) (.seq (.seq (.seq (.seq (.w4 120827662904004702 109005151219418990 254527761544843490 246929204092504819) (.w4 9784998648807758 94230936186065518 152070822656151822 130114863976221770)) (.seq (.w4 203297490331927183 154748704832162774 166000166129568954 7250796089121318) (.w4 102527593264125494 130114863976221770 150380993504412302 50738830366675214))) (.seq (.seq (.w4 39762783710943266 152355879641481218 147567764246958086 66924363084009070) (.w4 9823232540609562 2323158767965877 164457753175854278 256781751744923350)) (.seq (.w4 120823355029786862 18929628133132142 102531759431418318 145596434451858850) (.seq (.w4 247349144409146474 147708523206349034 110694675424677986 222580308624477850) (.w4 9816738550058010 160516278935165817 100135021654513322 152915677118270538))))) (.seq (.seq (.seq (.w4 92256299159853606 97180844275601050 50738370761001498 97884463034341410) (.w4 39762783710941362 152355879641481218 153622736126414854 222580978647633518)) (.seq (.w4 48308442591596646 231587516484093194 27236210943525782 240172000824858618) (.w4 53413779019466378 203442269346007686 235528758893154418 131522058454502622))) (.seq (.seq (.w4 27656958831296718 198933541494523014 147428624363357202 217370599156026378) (.w4 97884462979420258 39762783710941362 152355879641481218 153622736126414854)) (.seq (.w4 222580978647633518 226411733031522406 240169522628727437 247350643460869186) (.seq (.w4 32757863865454598 208646803359864033 234401815358410290 56650706848121654) (.w4 28959691108848478 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1602,94905178124557990855155723),(231,563544988357421947660139809430068328390715),(597,8397425189363090073351871040847902),(1803,3033249835360276033272618339596360044192710685),(20,2854823456830360632428005371353511462746062926),(1320,344405803145125939231621722491780152033353),(1168,2821372339365115083100688417335963308826427465),(159,702368727461482637483480495240523668463627),(1775,344405802516329141279554432123596228337680),(700,155960765444884683653980219),(163,735089671360931419207106192350765102931997),(69,76469981982884800127115323),(1608,76469981982884797509754910),(232,699663252970739114434303668399065098838047),(205,712662428773364558093308517686992353912738314305607760480102582196558750878960798747904288050884218301372754918104990471829537923083)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 189226262669230901 149534820513946574 113652709608852654 27658930194680438) (.w4 36668186686456966 97183734873915854 217370599202949658 97884462984138850)) (.seq (.w4 39762783710941362 148412086101547894 256781751724216590 152070822632557930) (.w4 226377248737008706 109004193355858198 148696514827098294 179376811711994830))) (.seq (.seq (.w4 127861736925108742 236657665229392562 42436336438151810 203296300536104114) (.w4 93661097211534466 97182038222506454 150379554734541834 145596434264561698)) (.seq (.w4 98586612766147690 129974757868636734 149538089083145242 144329779815977126) (.w4 247352241299853546 66927468309581918 131526950404165754 242285704394476571)))) (.seq (.seq (.seq (.w4 211462437794814606 38920574909881262 3870630975176846 27654931494797314) (.w4 31174189067993890 144049331299090774 200058560993761830 242315649033902966)) (.seq (.w4 231869807442593113 39200512365233850 38915120314390394 27654935789895682) (.w4 147704829426336550 113652709616455678 7252475470483470 28785315577271862))) (.seq (.seq (.w4 152070878519691910 219344169885470362 28359550973054466 130257040290814694) (.w4 152070878490725758 219344170084699802 31350222600605186 53131148579377529)) (.seq (.w4 167833052048328378 633320881330042 31314926556480274 147989989573593734) (.seq (.w4 148411149876137982 131803473332998158 200058561010405602 31350153989266294) (.w4 47643292898105013 2886181573037570 114636991611607998 8374191952174030)))))) (.seq (.seq (.seq (.seq (.w4 142923289555701014 218214551816443770 9359195483210850 14566920613462186) (.w4 492600536662126 27374298357367570 31317507816751990 242283638608431902)) (.seq (.w4 121529636552639282 144612264091127414 66928443249069082 144049460181538998) (.w4 235528840501596390 131523682076661302 182015550485892318 200910304449990622))) (.seq (.seq (.w4 145565288231537770 8803632881404506 111816813046464514 199221102528893154) (.w4 144190206263889926 147147209501245754 190601194306732918 153619497680047150)) (.seq (.w4 85048168320797486 114774602383034274 150381337156719786 97885944762668186) (.w4 149960301490145834 68788520625836154 96762394198741617 50457346755595262)))) (.seq (.seq (.seq (.w4 100700729017567138 121812000683657858 115760052577702138 152352976286193182) (.w4 144193105432350806 66959873817905782 96762394198741617 50457346755595262)) (.seq (.w4 118152194753496994 152914659183107002 199217447483415078 147145693519351814) (.w4 94228148878252214 229304175518616126 147708497534191306 117729797607299447))) (.seq (.seq (.w4 15699989023624478 152631848551521230 144332374022229658 144190047350231270) (.w4 7530407066537130 200061876809964314 199321511444287582 35117553157997278)) (.seq (.w4 112099267074004002 493863282999978 40041041734074378 200203520470356002) (.seq (.w4 15693103997588542 185991589744020766 113649535633526886 152352976286193182) (.w4 44122282793963522 148407911280479402 66920733802303758 147147209501245542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147430067643553974 120507207912460530 35117673417087890 235527672346252322) (.w4 114068814506561178 144190202012700038 244113681142847654 152629915644792030)) (.seq (.w4 27520288699781374 145594153622111002 44124718050251838 152350373589745670) (.w4 31177758366961750 7530329758695870 24598375298700854 91979261000484693))) (.seq (.seq (.w4 97321517285836646 24562112749177542 151647691065985850 112801575825773630) (.w4 113652709614358626 94228277538000090 222016903397183758 3590848211783782)) (.seq (.w4 153056676666605574 23999459146927170 152352976286193182 222583787589013590) (.w4 247350634949053662 185568615932595866 50738856081430562 147566218011018654)))) (.seq (.seq (.seq (.w4 24596691579375718 147148231838602841 120267878466752547 182330044105037990) (.w4 114072310742713002 148414813371833114 31173665057872534 145317622152626490)) (.seq (.w4 147428624355232878 152211998330785894 247352928412307690 24137318032838658) (.w4 184999941814295182 250445867462361902 117589008558130630 17803711223762290))) (.seq (.seq (.w4 39758351197864730 144049460179436658 244112654656277662 94228131601124574) (.w4 31173665057872534 145317622152626490 147428624355232878 152211998330785894)) (.seq (.w4 247352928412307690 131625589731561474 250445416424215346 117589008558130630) (.seq (.w4 94228144494546290 144332373972163222 144193105366946022 37084343230729882) (.w4 222580828266370582 158119266140193583 146297493233536202 2188738982383666)))))) (.seq (.seq (.seq (.seq (.w4 147704305547153394 44121539896742130 199218349508853766 147145693519351814) (.w4 7530407066537986 200061876809964314 96300579046494302 110411448028824250)) (.seq (.w4 182329133665295310 244116361266004650 112101908639583454 31173733998332534) (.w4 152211998330785894 247352928412307690 131906944449187842 50596645425058614))) (.seq (.seq (.w4 131661692137443686 68330887654475206 121108197381967166 12462575694054058) (.w4 244110124991971678 152915939131723878 115901335444854326 152352976286193182)) (.seq (.w4 202028671017619458 114075282924310614 58057519014255387 131526370727892882) (.seq (.w4 210196350326184875 254386847859280226 68335654945626442 147989976711759534) (.w4 211215862009006 94228277603145326 199217945682185282 147145693519351814))))) (.seq (.seq (.seq (.w4 131523583292414134 68367875908111782 131662499578188941 3173489175104606) (.w4 111540362966146154 153056659528945766 100877608567771374 153761442101660709)) (.seq (.w4 50878159049788478 117592650569681618 94929521215081266 149678070642838594) (.w4 235527672270229598 152211998330784986 211215888486634 247352928412309102))) (.seq (.seq (.w4 94966634002455322 131523690492664253 107878435259062719 81982887746538478) (.w4 24560235805741206 148411218466638530 68366123436935798 198933124882826257)) (.seq (.w4 118433356011606066 68330990606026454 235527556252637630 94227229632695454) (.seq (.w4 7251393124305470 1759697598350130 199216811949759446 147145693519351814) (.w4 47399454633957558 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1581,1139491528017256507),(1629,76472860057816297943228561),(174,145382664874584184661893260),(1032,69277487718473),(1734,9334714570578793553951),(674,76472159072502406250504251),(1647,77076658875804470293438537),(485,359950226732485672106897856069623834183026972428320828),(336,347130055252981897645770038429264426319901)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47397848412259649 191054097635545893 157418941664005318 53131148668896918) (.w4 94791596873945978 148133858022329786 149960365973115038 152211998330786018)) (.seq (.w4 212452839067882 247352928412309102 92256299235744538 239571836005583498) (.w4 203157843792824182 50458948821781506 24560776971748774 166002828985699010))) (.seq (.seq (.w4 235528763187597410 114071267028438238 92258111661478010 203579669593263210) (.w4 110411456707762970 144332373878705438 222580828364148966 68367248749828982)) (.seq (.w4 50879997296973489 114774168486480394 100418682742574062 222579870581591262) (.w4 111819948231166582 147430067643547854 185003880260863863 117025272647581746)))) (.seq (.seq (.seq (.w4 112099249976843294 70787519809430 116882971586795082 118152014237604138) (.w4 131523690573665946 152352976286193182 202028670982623234 148415131298762838)) (.seq (.w4 200058560992053898 47359043289684854 250445760232457011 12885290585495830) (.w4 47359043332543170 152634459860963430 152352976286193182 202028670979870722))) (.seq (.seq (.w4 244116722164633686 110408659516885642 112806772949585286 152211998330785434) (.w4 211215888486634 247352928412309102 250760465222015770 116467188871007577)) (.seq (.w4 247350643490098514 24523609473879106 92260920521461894 60172914026318466) (.seq (.w4 115897422821133426 152211998330784926 211215888486634 244115966180136558) (.w4 94931449630363770 250731478413935938 15731913532315190 133071364767815941)))))) (.seq (.seq (.seq (.seq (.w4 111397379381073046 254385902918762866 123638538708785482 148126685496285886) (.w4 149819572649922718 147428624454586534 152352976286193182 212452708126722)) (.seq (.w4 247352928412309102 94930251334490906 250731478443429530 121815372241869783) (.w4 94928881385675126 152211998330785434 247352928412307690 188344842048049154))) (.seq (.seq (.w4 125609748314000382 81705755096716526 147566136372169698 3592338669505758) (.w4 152070844233220102 244112921048849046 199216811844766786 147145693519351814)) (.seq (.w4 144049219756038326 84517763488517786 226098608404892482 107034551598783594) (.w4 122796828080016482 94931423895165590 144049460181408538 199217447500058862)))) (.seq (.seq (.seq (.w4 144190206263889926 147147209501245542 185112432484227254 204142258792368962) (.w4 120967275242130210 207099223689858126 235528582799232618 144332373942406810)) (.seq (.w4 222580828364148966 185182800058588022 217372381559196725 226661468260075834) (.w4 147566626030553922 159075095103213670 82966602752132590 214561630474538062))) (.seq (.seq (.w4 235528703058319018 152211998330784986 247352928412307690 92256299324870658) (.w4 109957711651476622 247912416687492034 110413088795332706 107847667205343874)) (.seq (.w4 104502122964913062 50598080074157094 108441200538225718 217373639984614114) (.seq (.w4 115901898087665762 94228277639974106 248334186671311422 114214121939209882) (.w4 238061445229648422 144332374061944934 222580828364148966 81806563270007670))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107456364557699118 81982359469101786 99859276060099998 115901717609253514) (.w4 92256299205332126 94649330430186638 214562137387241086 199221364525304938)) (.seq (.w4 147145693519351814 131523583292414134 85082978047658635 91974562230507554) (.w4 97180788387546530 96338270466018002 205831997672068622 196539973385394674))) (.seq (.seq (.w4 130537389939559050 214557717883329134 147708497406263502 147428624567570670) (.w4 11048066889878686 199218349508853766 147145693519351814 244115966177385334)) (.seq (.w4 185142981370253434 229335423436033690 131523690657942794 152352976286193182) (.w4 144193105432350806 113680880337623834 109145343267111201 50879572112902834)))) (.seq (.seq (.seq (.w4 235526933488408650 7286581757020734 113930448047774669 187397594416614746) (.w4 56653970865721902 50457329570614386 150379554734541514 7529522205759522)) (.seq (.w4 147567768593828974 149960357382918258 235528844797217966 153619467748447798) (.w4 94649364766462074 2181741387943578 113929533167179414 109989287156452466))) (.seq (.seq (.w4 101404248811440842 113933540439525691 94649364690048206 247352241082535578) (.w4 112666455235334238 24560244452301466 187395386776292046 153621116925182014)) (.seq (.w4 185565473008585278 7815373840386790 50742498235979322 5700098270234938) (.seq (.w4 244112049138764866 211215764492322 152211998330787438 131522715612942570) (.w4 148412352389782054 147145547486270606 147430067643553974 122654591740709179)))))) (.seq (.seq (.seq (.seq (.w4 7536372749244370 147567768506534530 115763771937591410 202028670986813542) (.w4 152211998330785826 144193105362096362 94228277724256438 5703882097756734)) (.seq (.w4 97604765068790942 221879047846037118 240171906222196998 94223922505911686) (.w4 147708514619692174 199217447485509274 147145693519351814 244113573976676534))) (.seq (.seq (.w4 250448818037494927 153761442157367614 51020081966681150 149676099184297382) (.w4 144052238995492958 144332373957610670 222580828364148966 129974452917181302)) (.seq (.w4 131526632630457486 204146248881703999 129975084362436710 152071252293390458) (.seq (.w4 61297572685253806 110275241921547634 185144132456749666 222580828407798554) (.w4 247350643490623594 152211998279536866 213540747894132970 147427086887881006))))) (.seq (.seq (.seq (.w4 213608899377041510 108017776945990637 223000974855046766 148130718469916922) (.w4 129129886226780278 119275410311518403 107175473688808030 49753113880627442)) (.seq (.w4 50459172095593402 109564334441694622 217935335760530482 21607939808629058) (.w4 131665231085110090 100419253903760334 147708561864592578 152634455563112566))) (.seq (.seq (.w4 147430067643551994 129974311187189410 110415365110699958 244535399752076970) (.w4 152073648792865966 64952002355302759 21609782443182054 92962898611474078)) (.seq (.w4 3589267819400462 152070341761632886 200058393506680830 155167829135399798) (.seq (.w4 92822336235342986 17663772576124574 70023156253261830 50596679778506166) (.w4 155447891032869946 148271464572850350 176656546 0))))))))
def a11 : List (Nat × Nat) := [(1761,347130056165883467197193895496629410209918),(1727,9408767299934113759262),(1581,139098086514747),(1517,5192928284427538758342658519163027),(1584,348491518001401016388346322428159228067868),(1113,76473302775162220336627785),(1347,10247527641840041463024425880785800241124698669354380776088322900723463359075572300565633776583912777859235610170764986392588)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129975092874908941 1763094918404022 147430067643554766 102248553457195202) (.w4 107455531286338266 156717444707454174 94230541064932418 244535915183410842)) (.seq (.w4 147708390069570734 114638039511372135 355174696419646 125750494218488886) (.w4 114773434029510698 149679101465923858 247352241222389766 129974311171723358))) (.seq (.seq (.w4 110415365110699958 244535399752076970 152073648792865966 198374533409901698) (.w4 129132686645203262 109254281926875318 109850302088155454 79588602342738426)) (.seq (.w4 198409173326563550 153761442101660705 147427086833224746 50457686170438691) (.w4 110412045165464610 129130676491718298 107424694578256054 147565655458777894)))) (.seq (.seq (.seq (.w4 255338033869426790 180925684287865674 216388447547625118 106190457308908526) (.w4 94227118054641262 144048304925380250 83953663535943158 222580278589462722)) (.seq (.w4 156749674097086690 202311211105190889 250442727771537970 80574675359960602) (.w4 129975092838992122 131522058451490742 113931392829037350 122934267023134266))) (.seq (.seq (.w4 223001108069157202 152070887202033238 245274757039855158 220328126703799665) (.w4 88456292477244674 165299493741987238 210759235873609046 79449041712253526)) (.seq (.w4 245239855952234338 129977875949882870 132085502322218934 149819564061823074) (.seq (.w4 94230541064933026 144049460150213414 255934710068645530 131913017552080546) (.w4 243548072808878910 175573416192052646 131660553910295278 52144783571751654)))))) (.seq (.seq (.seq (.seq (.w4 200062847402710962 112944710008511350 92960514943288202 244536233063026330) (.w4 93102420673892578 89443366246224186 173357969085763678 245271771846875897)) (.seq (.w4 103234162716908197 147709218924205034 159920297388085402 14994110935008362) (.w4 144333022387831510 58765225586688906 96200801554861518 50597040572405126))) (.seq (.seq (.w4 60590033624437562 222580278589200934 15555523377827962 19778116322530870) (.w4 56086945081924558 94086157111461698 170788075345218254 155307832133620026)) (.seq (.w4 131664316361808678 105344287601692898 61575604051055594 217797510338778502) (.w4 94085981096709134 110693090556315046 197954761474904822 155309107885577558)))) (.seq (.seq (.seq (.w4 187959762714038586 89441515059220754 66500763276872054 147708493146558562) (.w4 149819619895087214 131807450554899318 112945315584215670 223001387247928202)) (.seq (.w4 152070341761633946 195419312296660990 149677696950932498 115901898085830750) (.w4 94228277704199766 144049460150213414 108302695343820442 250447847547798986))) (.seq (.seq (.w4 60588955682540730 122935692918459582 2322183775522858 36804070931894262) (.w4 47499536053508342 49615326951572710 102249081747738270 66500003080899266)) (.seq (.w4 31883846592039506 149819619894956130 200065527466758150 94227770828069750) (.seq (.w4 144049460150213414 66537678554861210 237074470420549069 51019476345623222) (.w4 159387028831798694 148129623218390498 245942598576705646 147709304900751678))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152074318811828318 149959279347961854 32018145852818915 21608167346605478) (.w4 152070878635164490 204950585592581290 67912433100720642 65516365354436042)) (.seq (.w4 147564873828995882 94230541064933538 92959140547858090 152070341761633946) (.w4 108299925199753214 65940205742524914 147427086889847758 152073648778972334))) (.seq (.seq (.w4 176138410758149991 117586564690543226 144330801922774390 247352241222652142) (.w4 210758419761664094 193342765402230262 190912402327278277 69139454881632354)) (.seq (.w4 217792919087810398 90566736339473078 90848194119800514 88455064110959110) (.w4 171773250696840606 110692867215657814 155167820588191390 125755377721088846)))) (.seq (.seq (.seq (.w4 147427086887356258 129131221993197670 244534261636208822 131523578908708014) (.w4 66537060094512354 129128533374212141 132085674109769910 114215934392470606)) (.seq (.w4 182646089294221538 214842006056799733 88318346772550962 102670761649046950) (.w4 194008927843715954 79589804971068418 100140695163962838 149678839456401998))) (.seq (.seq (.w4 149819581239857246 129130667910830630 114215934393784502 129974452887031806) (.w4 195734675718735714 247350643533878677 122937595693405595 147989989673861206)) (.seq (.w4 193447691533488382 21748449661098870 183000970638200078 3453645479806058) (.seq (.w4 214843418888968614 148271464510064298 152634455557872502 194573415281266938) (.w4 152070878527425806 71582242865239 152352735636821066 46203015266111730)))))) (.seq (.seq (.seq (.seq (.w4 49329874901209982 75791164213893714 50455946673719738 12597815592291646) (.w4 194433837572492402 152775201644282474 94231297045238010 129973585321987150)) (.seq (.w4 245945553511974754 125755377721086274 195699495609505178 147427026743135914) (.w4 144049460271583354 155484316654571678 147705993401931889 217617496446013606))) (.seq (.seq (.w4 119276561330014650 193869311162648214 194433386538277286 70587493324755266) (.w4 210757088295980054 194573415281262678 153056595013340430 147430067643551986)) (.seq (.w4 148414474081734306 144048304925379190 129974452905905378 195699495622477666) (.seq (.w4 204708454620434658 70019801797956278 155305371077772714 245941447484574154) (.w4 210760889311630162 147708493146557578 129130659352613026 114215934444247222))))) (.seq (.seq (.seq (.w4 129975101431025662 87644363356702562 18231549952721437 1766324646511034) (.w4 250409868029137130 33004240329053910 3028529806904822 129974452965150366)) (.seq (.w4 200065527462430562 94227770828069750 144049460150213414 66537678554861210) (.w4 37789207512417317 70383964587074 238767142754914282 20903049857536634))) (.seq (.seq (.w4 131663508901659834 194153079816523914 108722611095279290 58055770919208350) (.w4 33009338427573870 110832642642346050 148130718478177962 144330694641913958)) (.seq (.w4 247352241299853546 94227770798706782 131523578873453350 66502159190265058) (.seq (.w4 250410078621994486 226942702562777482 117592130973272658 143628561838834718) (.w4 242562403358150646 42573723898812662 144330703229879682 187290911837460022))))))))
def a12 : List (Nat × Nat) := [(1409,8985741356796049412830332487622782),(776,10912570269142958103105321359794302),(1174,46407427392474640309285648447497509004124626444435),(938,1139523965288431689),(1584,62265103701469555983769629),(1566,21103806808539248582368571659464810530),(376,2609467611972112035578717140081195718612983837),(1497,76473228988184827866013769),(503,39282294890609840402615448467303543193956055621678),(1382,4868142297635551942908335947489297),(1381,5537692071403364147629726544273442),(501,42207735514581258170704118378283556942),(626,1940320019809056847529270997120475754613940235),(472,9334980346184230051869),(675,76472158995956060958302272),(1330,12706233312575649288648009113046417013266809540520823019257903)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 244535408428650137 125749918789733550 57461795271807202 117587943427869786) (.w4 100139965020833182 187255246301760078 147848569159091082 247352241219899506)) (.seq (.w4 244534261620740190 132086146602568878 95107998530211186 3448135036771449) (.w4 60168671649664422 57633756208893042 50598715562989686 92819429599544774))) (.seq (.seq (.w4 148130718479748170 147430067643551902 94230541064933026 131523578873453350) (.w4 220364363166453106 111397473765102001 147989989614747702 200062997731676386)) (.seq (.w4 167587178043349878 178384790154449797 49614622671700086 1626123100455546) (.w4 80011072655397530 58478193838196122 122937617097757706 22312258467729966)))) (.seq (.seq (.seq (.w4 247352241222652158 114215934428778590 211216426481684478 183030544601258377) (.w4 37085541695164458 224829479825375234 250445867389224150 117589008558130630)) (.seq (.w4 220328053497206642 152915939131985926 222580837042558518 114215934393781922) (.w4 121108639679057918 95074605239175010 68473630774958199 194428889783539698))) (.seq (.seq (.w4 131663508876101270 71567192572102042 250444145141157006 61293330300082194) (.w4 210761112704453710 147846761002109582 147989976711762018 152634477037817974)) (.seq (.w4 131523682076661302 148414474081734306 144049460150213414 128108329344240866) (.seq (.w4 113929537329365710 89580955453036026 52992249304781074 114212970917989514) (.w4 162624626781654178 194433996380636546 131804688778855014 250444828099812214)))))) (.seq (.seq (.seq (.seq (.w4 66500917942749430 53027489657327190 175717366358017253 21604821634843066) (.w4 113790290284843242 250442414290308718 147430067643549942 129128675013365106)) (.seq (.w4 96160507189336246 205128641029932730 72550246258776266 7388746218019662) (.w4 198936895925718478 36809504146264638 149678822140215798 235528836204400742))) (.seq (.seq (.w4 92816427395649186 152070341761633950 200058814413475838 164353845058542454) (.w4 51161717013814301 88455506503471454 235244925933259634 6544755155733966)) (.seq (.w4 125755751374192646 80857382985468534 80435441230614042 147706457251060442) (.w4 79168138036974690 129128675013103738 50598286151456950 149677696950932242)))) (.seq (.seq (.seq (.w4 244533003195189838 147426532833300706 96726854459919534 70301590373471930) (.w4 88456421416310986 50881912996566726 235249826600913778 255793973646788598)) (.seq (.w4 147563366076322498 116040934848925858 127018050812186282 241859828433492942) (.w4 183596561202874102 148410097490530930 222580278528379122 171771648674828442))) (.seq (.seq (.w4 92820941371149086 152074318722961054 114212970901082110 71745949168636070) (.w4 231444944998306213 190913549083806162 111396486026694094 919327174361474)) (.seq (.w4 146015369761325542 217938071790096442 1196807703692398 164314464432881670) (.seq (.w4 149960365972852834 148411703849455622 80576088397384310 200060803094085682) (.w4 66500930819398518 90284703157522006 100139965019523606 131662753026739274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144049460271580642 121143278605110938 70301328380465933 155310632448101298) (.w4 97325284153822066 50883210066725526 233135487123393998 113083175356400214)) (.seq (.w4 241862444118510962 50597040568077314 110692867215659794 250446326979956382) (.w4 80574628077701358 94227779388770146 147570719166500986 149538089083015326))) (.seq (.seq (.w4 114213112652173474 222580351700242430 128988324177287975 115901850844075242) (.w4 118854688123688171 12038610928342822 22589631764956046 70710215640230)) (.seq (.w4 7108465117167626 129552541079638058 94651752785972838 185567715000257722) (.w4 153480864801560950 56085721076536554 88737758901767170 50597826497940194)))) (.seq (.seq (.seq (.w4 172195441687464802 147989976711762018 144330690313785498 147430067643551978) (.w4 112945285618666718 115195259950271586 244534467778907210 99719332154674302)) (.seq (.w4 186093201061120798 232714017667092962 94226628384592138 53272624847720546) (.w4 90285806805781302 50457183546967454 147707050058517338 110697497183456458))) (.seq (.seq (.w4 112665750902902426 128845181384333074 123923801660130418 185565881119084130) (.w4 188382799810861090 108158905197074902 50738856079461122 103093339151075794)) (.seq (.w4 100982203924548446 147427022432701514 114216020344639590 222580987270467582) (.seq (.w4 92679078603591950 70341022360866458 124630143391698545 123891277064900190) (.w4 21603855265634770 252806816398383574 7111218165121146 147430067643551134)))))) (.seq (.seq (.seq (.seq (.w4 118995425646517267 80579541563153426 55523346647161762 50878141860613178) (.w4 232576011781213546 148129451403187474 222580914259693670 53276739426914574)) (.seq (.w4 152074318767917642 77618465598967450 4299237740350566 127690428914271054) (.w4 113929524580778130 209070162584176947 87751368107428866 126595842601195562))) (.seq (.seq (.w4 185847480484042514 39054663766442242 110838037074609266 128851280315875530) (.w4 252838851460140442 200062989133615206 222579874876824438 53276739394014306)) (.seq (.w4 152074318767917642 61579004626964122 48065737103317250 144750965748338374) (.seq (.w4 78888664592093210 110128779162354882 43137532688533726 634871375266050) (.w4 40328602687832074 189784719954216050 200203520428148562 132789524793068974))))) (.seq (.seq (.seq (.w4 249042087514276454 147708514695580158 144330935160213622 147430067643551978) (.w4 112945285554444470 70300001201097290 244534476353245354 129832465637874135)) (.seq (.w4 130958945206601122 101267724720214282 144048304836907178 53272586159069366) (.w4 108128678296623910 213012105024965638 129834935168469230 149960357382918554))) (.seq (.seq (.w4 153618982320934062 143768297566214950 162376360411731574 126700417524111133) (.w4 73519110887186 115759000242558342 120827632961656374 198898564417654390)) (.seq (.w4 71487734351166 42857844517705510 130394775573168462 42299030620013946) (.seq (.w4 151644860714254786 240168577581646430 120827104571624862 108441591493106594) (.w4 160512653886817842 39950370 0 0))))))))
def a13 : List (Nat × Nat) := [(1249,675953649050956990271426150417),(1737,139102046543945),(1338,10304097980428428675339309025951802),(711,9335137999113250160713),(499,626470504116056735169791795245),(1796,2821365533218667079278090624136905178393157696),(1320,4219219095311451933264142436278414),(1476,703197092376618517521336836107),(588,3189269293116233434607992356465946840260624409),(1076,189338635863083514107291698809778775723230383596634157),(1653,42041622597262742116033018302925512749),(306,344404972296493982577078882394254023925824),(1153,46953349462049458700815403650839616656533606342667),(347,990420041180291300327341301902),(304,1160645820654227729312951898081105380762044227446826811568435027045919889416870487378218610643989224701050891)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43140569437504705 144330870733607010 147430067643551978 131522011247086814) (.w4 232711582559438314 8938280068089035 42890116989525022 145738477515375885)) (.seq (.w4 145035627694988214 6545373578073650 48491656106148350 492587685840146) (.w4 8796374350888962 152211998279536802 247352241095250154 69138685975007326))) (.seq (.seq (.w4 69211106687518466 181340449212137781 74907956604901650 128425498656180342) (.w4 171494760761590158 32019086536934674 248896565402603206 88453728338380142)) (.seq (.w4 123215724794154038 160514809925798634 229336365304713394 130960285332344954) (.w4 43136699477983722 148271460278014050 144330694636540070 200065527466758374)))) (.seq (.seq (.seq (.w4 153618505582713718 244533011784993354 10873288673396686 11754108060108134) (.w4 114635406687930290 96341878324792626 97181273677960354 110832659934414786)) (.seq (.w4 123920906946674738 160514788418457166 21603734910867490 129412649799323862) (.w4 232710753550143074 147708561864593506 149960365974556790 235528836199157758))) (.seq (.seq (.w4 115901820869219894 112945285554444470 53273153075743878 55774332628441894) (.w4 99859697083943874 147568077761351830 149538089083015326 222580351615045794)) (.seq (.w4 153440364300933926 147565969014852374 17420862085730406 80575362514099033) (.seq (.w4 198899621009494122 71487734351166 77479854985385766 49330029535758386) (.w4 1759435604691678 150378489602317050 48907567953679086 229336296475791574)))))) (.seq (.seq (.seq (.seq (.w4 130256288652401322 43142540845716962 149960301430899294 247352241222389766) (.w4 92679039986634846 87894068459013610 59607680097650226 148129691876132258)) (.seq (.w4 43175740833602342 40606684655323053 199921989652906382 40749677126030870) (.w4 124629408932758546 32018420714507590 7111213963609814 55099209998860338))) (.seq (.seq (.w4 151652239465584502 129415119331068694 43139800546741950 69877981989507962) (.w4 114912689717839410 147989976711762106 144048304837300386 200062989133615106)) (.seq (.w4 153621761167924086 131522011207896206 69913492904412650 50878206365865093) (.w4 185846531367306654 129834123374040998 128989904564847198 69883264784599674)))) (.seq (.seq (.seq (.w4 147566084826138574 131523578873450590 70337002449606838 95497702389781673) (.w4 188666061545869506 51723022144704994 97885631198333390 88455936024316458)) (.seq (.w4 102389668889036190 92537980399326210 94370681452826250 147708493145115254) (.w4 114213048227270774 113090034606477310 131522565220273286 188381810835687718))) (.seq (.seq (.w4 102388066901888002 21747938504152030 144048304836908682 110832917643729078) (.w4 209494383981072026 102528804354853078 147708514619427678 79593442863781107)) (.seq (.w4 149960301548735202 128423961224845123 123219731948703098 147709455189479102) (.seq (.w4 244535885225989686 49329780532484899 116463877348987094 154882269686336790) (.w4 236230827222044974 248896118686025890 109850989302715390 69738103479536326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92259181215679902 147706745016356986 114216020345032858 153622156309499910) (.w4 70301822250064678 82404254128344142 21744592747137539 117727555517843267)) (.seq (.w4 21184781297354562 178953473985681034 90144356368845382 244535399798475950) (.w4 185568169170143182 50738856089163810 106611772113356190 92254087310543670))) (.seq (.seq (.w4 90148376502669434 131522668371578978 90179691105164070 99156194296141073) (.w4 102528804354853602 92256505355242334 21609400062513274 147708497386078818)) (.seq (.w4 113090034521672878 61296112253896654 58060847593883910 102389651709298082) (.w4 21747874113983454 117309225673097826 147567768487661962 147708493146558578)))) (.seq (.seq (.seq (.w4 131523578906611866 70301818077518006 117305360237103619 242984779141384455) (.w4 180077170475468962 80433989536518358 238060277043235606 21747539175083274)) (.seq (.w4 144052367876358758 153618982328668166 87892689774513294 81279384907351458) (.w4 147711456618547998 242387135613306830 76631629101073318 82407179046292910))) (.seq (.seq (.w4 255653618407770350 133070110730158690 65376559917764286 87893918070545314) (.w4 100135253458224546 114212979433998850 147430067643551742 113090034606476954)) (.seq (.w4 100419249663412175 149960357382918330 88878955933502247 147708832452516958) (.seq (.w4 169486173139570842 144048815884930122 244536074067709594 248054265380179118) (.w4 39759820117972530 6825770333176850 119134659912728758 124203661759153518)))))) (.seq (.seq (.seq (.seq (.w4 90143042064422538 131381922233257526 55664801438831434 122794998382921938) (.w4 227508165091329934 150101137877439350 148130709889288986 144052367874789478)) (.seq (.w4 131523832304570370 153618033104328886 65515764099521318 49159511761951694) (.w4 144749604182360086 25267475361240654 116747074606662470 22025784153932978))) (.seq (.seq (.w4 203580352607486602 117871230757833966 144330694636540070 200065527466758374) (.w4 153618505582713718 50737945636965518 147567764246960162 2188828098272038)) (.seq (.w4 240172498983128478 83249756994077306 78886757500913994 79733037911577418) (.seq (.w4 147569890164803474 222580837042558518 226521516611930358 234261000511623286) (.w4 227507825863233702 172094226457631694 148129296806777677 2188828098269302))))) (.seq (.seq (.seq (.w4 132789881267883438 247352241218063634 110695206968463454 173743906228605794) (.w4 68189746302620458 22876475594966434 148410497032721574 148130709828213058)) (.seq (.w4 131523759293796454 250445425092794550 114215934449092558 122513613712300355) (.w4 40039826177989550 114776603767409926 90848842812036250 50596666856770274))) (.seq (.seq (.w4 169521429407927138 247350085110008630 100420847378043106 148411635094458638) (.w4 120686409997552246 147567652586722470 147427091182456990 170686181721444506)) (.seq (.w4 249320392863321497 120686409997550202 70306018486719654 144049640516291390) (.seq (.w4 149819564061823074 3737006086361182 114775864934727690 227506103585676150) (.w4 84906803808377014 63404117786298754 113787816272137382 69491254599425062))))))))
def a14 : List (Nat × Nat) := [(304,25923029024824507311320486357844041739),(324,14312723823980539774579002337313011274630396244072344502607884),(491,1064700371771600645917091635342),(99,25257238647175037910070423760064954393),(123,20144984069502576165011),(550,131782249511995000776630419),(1488,1342003475629972044022807912595),(495,8855193840941751738413),(577,72542412027781484388950061),(499,9334840712050826944557),(713,9335119980865980309651),(710,5132019151058242782623786050150458),(162,42041622597258814214104075665161740346),(1240,5152326298304707191251720764727358),(1616,9334894770644484431921),(1212,76471421067645767664926793),(1609,76473228848550692583251985),(493,310793977496506784822773948064168250689781593819004832556572229534021746601284181006787540562357518712861)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91272193305675697 52148537511189510 189228087936097294 65656785160310022) (.w4 235527672235494206 94227702076476558 185988273918511678 149678822273257866)) (.seq (.w4 149538080495308902 222583800405105614 32025497791994178 29485292172680194) (.w4 61576085099711794 246788500973096050 52149800175868966 235527590700451306))) (.seq (.seq (.w4 114213159850675338 131521998306872930 144049640605683046 149819564061823074) (.w4 244539029050953822 61718775806793910 110833248314268086 214980093338783310)) (.seq (.w4 87892264517174682 150379554734540690 92258631325915170 227506971165395574) (.w4 147565402109971238 149538089083015326 144048304837300386 153621761138560666)))) (.seq (.seq (.seq (.w4 120649358407834406 204147369967164338 20900146252025438 144049640660212262) (.w4 149819564061823074 70302200241131614 171178965847445090 97323600473952562)) (.seq (.w4 88455064072947258 114774567912938642 88878462140485994 123922414568408482) (.w4 250442972579434078 238061002784315970 2322385556932318 235527672318725710))) (.seq (.seq (.w4 125330184617006646 92257952780584910 229194579855478118 147567652586724134) (.w4 147427091182456990 236551326166487194 169802904390273557 88878462140485994)) (.seq (.w4 147708493146558562 148412077476090010 189226266987893099 156853479192464226) (.seq (.w4 250446309844257866 117311914255123022 157981655434991986 147708493146558562) (.w4 144048304837169306 244536074181480090 179902516730203278 90989915281625382)))))) (.seq (.seq (.seq (.seq (.w4 144048197469537698 153618033121495670 169910825112771366 207658437023174674) (.w4 6544295356203318 25833053614047414 127300818488721530 68189132189012858)) (.seq (.w4 200062740028919922 112805110701038454 114215934449093414 121389732293054142) (.w4 185564386494945039 147708497393555490 207624988772208762 20196398778227706))) (.seq (.seq (.w4 229333882778750462 65796324275985362 153618033047570678 131522011191774382) (.w4 18690364190167434 253124071565761557 174166457945621214 120263909799038254)) (.seq (.w4 22028837926407682 18652435406324302 90988605316600698 80714957516244882) (.w4 112804161424530386 144048304835465330 157979976120340750 94227229611199586)))) (.seq (.seq (.seq (.w4 18686915453852022 61575638407386233 154743937290539186 97182364764936326) (.w4 114213048227270758 131522011247090214 51162849971507322 208509969991404846)) (.seq (.w4 112662818468201626 221174479990621350 108156770538553686 40041028879059714) (.w4 145598697744302290 100560180373034554 103659793928096958 63826441769257462))) (.seq (.seq (.w4 100140355861677818 126034198247574602 21040780760124762 18655360119800422) (.w4 147567785671334262 149960357382918302 200062989133615102 115901335444855670)) (.seq (.w4 157979976120343334 8233145224430099 196828204322062678 111253055524506806) (.seq (.w4 223424510331524330 175431355920485378 50457514219341214 180220339016372418) (.w4 130959297466928202 125608811819375566 147708514499366542 144048304836907118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222580837042558518 157979976120340750 18686915453848138 181732117003309461) (.w4 191193550964726366 181624131904279166 94085981035763750 108159454941218362)) (.seq (.w4 50878678706096602 103093343446043090 147567858780670814 113086108905443482) (.w4 80434856968129634 207099227819413898 100139118881214058 102920124284214054))) (.seq (.seq (.w4 100559656390952362 100140557825544458 149960357382917770 113087259984465070) (.w4 191231076177480266 188802001434250229 80435011582495754 8514753365054711)) (.seq (.w4 236233420231381486 97040179903271218 223422306856667582 92679039982833766) (.w4 50738731461840330 99998587674498294 244536074067712182 191192490196798638)))) (.seq (.seq (.seq (.w4 61860446242016754 144048781561498702 147566707693912594 1479102995405007) (.w4 144893661636526370 223424158086141518 16114444572361566 119134642762225214)) (.seq (.w4 63826441859040686 150804825300993442 124203898025873590 191192489982630862) (.w4 61860446289199306 2323175830915310 131100803884322410 144189952825430114))) (.seq (.seq (.w4 147430067643551974 153621761138560666 111539280727710502 147704563302206574) (.w4 217339702398879694 50596675500184594 147708497383852482 47046100162251998)) (.seq (.w4 49328779791368214 118715926277330706 126174828581817830 247352241218060858) (.seq (.w4 633530233622622 125045969231748122 113086241964100910 22630739018454698) (.w4 207799101316858109 217334067193388058 257345126846629282 6548182419967530)))))) (.seq (.seq (.seq (.seq (.w4 235528694468247886 200058556731166362 108121776356006774 190494111196711942) (.w4 50738576907507746 147427086887360542 244534923142303846 94228277644037262)) (.seq (.w4 127617731316356410 2325872973253957 77759818114728578 200061773716457630) (.w4 111537910665124726 61861313897502378 124591296572362394 123747241021080110))) (.seq (.seq (.w4 124662033522950750 154887383844621438 52150886827098810 82687167901408206) (.w4 150525381749181606 144048201693333214 92680457248246926 191198876667675154)) (.seq (.w4 107421782571293478 127863381937424574 147986270040690298 136973562734907510) (.seq (.w4 23859189941999174 137430159654322486 137578619494269110 138138056164573930) (.w4 138701023310974814 139123184224374634 139545388099768110 139967591975292710))))) (.seq (.seq (.seq (.w4 140389795850948382 140671257943019286 140952724330057482 141374923910483714) (.w4 141937865274494710 142219559287721926 64811578460145774 134477369643173678)) (.seq (.w4 98309480027067158 150382720178258042 174170439529074194 108441011537121874) (.w4 50736223245371610 80720639772003638 124063160492956626 20055717025881038))) (.seq (.seq (.w4 114212614434394218 144189824012455934 149678964003508378 133634327684517602) (.w4 144471664043299054 152353019233245366 139403886124665998 141232945187326538)) (.seq (.w4 2326388497649786 120823350774666706 131526645551798646 235526332236371626) (.seq (.w4 148130705702590006 130256902862213078 142817942613593642 207803675460439349) (.w4 183597699519285998 5646914226418 0 0))))))))
def a15 : List (Nat × Nat) := [(1527,6021827394280214139775757834472612745605357612),(499,1139506922857766961),(1114,49876598197373892403765877228899769977988147183689),(1122,1139512970171719729),(1278,5132046378786750458918406290538569),(1311,745941488475207317896803287159367409999945),(132,9334714610161749073969),(1125,5665004582065001155563498827434423006115766442),(1341,27520383472708421763877832370072997370797199838293884569911340),(1147,236485216657586473932546007589760299782464446486749196),(1358,9334971316444852723761),(1069,9107435813812389725428627107438739),(885,8855220874084589379629),(906,9334921776848951648305),(1014,9334714610164433494065),(1314,46522494246571687786199015408552358793670664255928573865959504021186041976316101214395419459824043394663284065448386624646844781122065367051)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108162276858858489 106330297079760286 103659793928096958 63826441769257462) (.w4 41593560705861370 124060364433457650 202310614122954754 100140214313746482)) (.seq (.w4 2326525923363914 127582508369382762 191196407061485942 149678822156474026) (.w4 144049395758600294 247352241299853318 244534923045441630 18687722745433230))) (.seq (.seq (.w4 19918042004921293 117449409207802802 244538573782718122 173851818295101390) (.w4 98171031877651242 148271451688472674 50457543246581882 150383330010797154)) (.seq (.w4 193869143810314542 79731096521088094 116745124673947042 20759395879423250) (.w4 222580914260873318 94228277514275982 153618033121495614 157980293948971814)))) (.seq (.seq (.seq (.w4 50457544399815247 150382728715375454 255514826525840242 50738297752062818) (.w4 126034198349023974 20762346523525742 149538089039235318 153621761136988326)) (.seq (.w4 18652538373344398 131521998306873466 21466032890157862 191192511671632434) (.w4 202984478384654286 191195711309939274 18649862677400750 207102827057026363))) (.seq (.seq (.w4 114212472679372426 114073964179427326 235526332236371258 50457544399815243) (.w4 150382728715375454 255514826642756466 50738297752062818 147707698550082278)) (.seq (.w4 110837564710260890 148412502749546734 100420211674385014 20623717949706510) (.seq (.w4 4434151296178982 38498156406440178 3588812403835746 7107606318878734) (.w4 185991675642451322 20900124777585614 152634459852574974 80438937308040414)))))) (.seq (.seq (.seq (.seq (.w4 131519812168520074 191195359191826494 200065527390343270 242385778333653878) (.w4 229618514506615974 217372488933378266 145594033469587482 70400993465958)) (.seq (.w4 7107606318874722 148271464572851578 152493718069514242 111961493315197110) (.w4 204139793450602618 235528694508883114 126175657519158838 102914897236918866))) (.seq (.seq (.w4 58480272649815466 149399241387082346 255651518276639694 20900124870644902) (.w4 235528582799626346 110835593246084238 131519812166686010 51020480243145510)) (.seq (.w4 20056876759190354 250446919831327022 185992392726747734 235528582799626346) (.w4 191195260364590222 244535399683525182 70298944536120570 50738169004458551)))) (.seq (.seq (.seq (.w4 147566381224756638 100135330721894522 116890126992084242 244531955120015310) (.w4 109710499674165350 246084087619324638 101828295235275502 116744802480229334)) (.seq (.w4 250442972579433746 114213048227270758 110834223229114918 92256299235743034) (.w4 116889946707264074 20092421816255058 50456273016394873 154743855825619646))) (.seq (.seq (.w4 193869143742025906 108441200548191326 117729904796174554 235528763189563494) (.w4 110831341268310198 148412502749546734 131519812166683254 153615580666200658)) (.seq (.w4 101509910396082982 147569890268480930 107983946566275174 255514830795508782) (.seq (.w4 78748119300934878 96761565392212562 80434856988054698 205378390144780918) (.w4 885878986967714 217237433286690 10207017706525166 205409299969148634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196821379620602718 114635393781402714 215124507385600570 90989588734870942) (.w4 68190622470964726 50738851793142218 217373640078592846 115194259245308754)) (.seq (.w4 20058534600444646 33003548963963082 116889749018447074 92258017103908118) (.w4 111957301337590390 114071116673652394 70303196551648570 149538089083145358))) (.seq (.seq (.w4 144189952825430182 235528836206497798 131523682076661302 244536074181479646) (.w4 1196511317494927 36100357765136674 201888272825778182 238761705193538078)) (.seq (.w4 7108250371424714 118152714355671106 147566853684533414 144190133247217766) (.w4 247352241222389766 113090034542252126 43804787094261882 775329685510454)))) (.seq (.seq (.seq (.w4 145452303740764166 152915939222428590 159492905193901278 201889080280548414) (.w4 196403530967613454 121531449248258690 147705293287262158 144189952858722466)) (.seq (.w4 115904509430272006 94228277602226446 244537061921722010 147430067643547710) (.w4 125188343209297871 113927999744447486 151645006853378958 240733619285462362))) (.seq (.seq (.w4 153619617976357030 7951734739635342 50739174024744154 131523686279485474) (.w4 147710224106722470 247352241299852458 33007000908828766 185986938178573154)) (.seq (.w4 147710223983254310 229439638883994794 90988489264006878 92258837494798715) (.seq (.w4 102530745775885094 148414315094940026 131526645511164006 242423992739532798) (.w4 174592200911818242 7951734768341094 247352241308243110 32866023056445534)))))) (.seq (.seq (.seq (.seq (.w4 7956175884453838 70340958114485414 70302221607440069 183594701504582166) (.w4 154323979683302078 113932299023225706 76915238623845098 64248980676876666)) (.seq (.w4 229619777289784186 97182012452702674 97885923260042250 204146360576443810) (.w4 147567850226260818 147989976711106674 144049395758600310 94228277704202790))) (.seq (.seq (.w4 153618033121495614 81138643214211878 204147339805628387 76952175495024742) (.w4 164737703464469725 201748557640041474 4151758054687850 2181794226438242)) (.seq (.w4 144330694606651594 200063006321217770 152496617218183262 234650735477067878) (.seq (.w4 170650361580553918 131523699164121226 81138643213163302 96302103736815202) (.w4 61860751142097202 81138741940657106 235528582862015846 131521998306875574))))) (.seq (.seq (.seq (.w4 161186174697936038 257197775016755750 241016906631421074 114633572660478018) (.w4 235529351550537194 129553254163483790 172477530755105110 94226563853517498)) (.seq (.w4 185991383464742554 147430067643554598 190489704674136779 74193478423282) (.w4 145600785088315458 89582123812457662 51018883616803694 91271033684558734))) (.seq (.seq (.w4 154321544493338214 144049327039254626 113086108940963846 153618033104064634) (.w4 7107610502302894 52143989068074394 120686409999387198 200065802375993526)) (.seq (.w4 129657554126969718 247353830427919746 12037008877096158 122519446292204902) (.seq (.w4 170647720268861006 90988326167679731 150379554734540690 147565414920558626) (.w4 148412369567158374 94231211192945798 129378145026379418 172369138896671522))))))))
def a16 : List (Nat × Nat) := [(723,628946084324747692303426371731),(1748,42540427896645348753780986155690516538),(803,139098086514737),(56,23204159863605654271613353737649248004260399144976),(1630,11115386928470709023455637587238988),(546,460566288310986254263244791825),(1433,363988830105053767573338038289),(576,5192923314532239795354427457773585),(1528,633901773453778849167492407369),(1202,42540427822358669346451183816531320897),(731,42540427866930253638041935913083805761),(1212,42040993736091909666357548690930016329),(1224,1671622017608056760083940681801163334385807935348424920997171491495965)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50739727970669345 147708497504572254 114213159850676346 122517659524992610) (.w4 170648029419211630 92255014925177638 215124713579285110 253260972705290422)) (.seq (.w4 6406873665182406 51018879321836438 90708088062148610 169807633241672226) (.w4 31736374651587774 118855950843579882 12033272307844822 129552541085535642))) (.seq (.seq (.w4 247352241214918654 148411132684210270 185988076370594598 52143989068077026) (.w4 244535399752075838 148128953287480011 11470415708262518 201887946380215382)) (.seq (.w4 16115746089402922 251674164694810690 126031320641897858 247349805950504238) (.w4 29485292171334435 123219401344484738 144190816018173266 172372738071795254)))) (.seq (.seq (.seq (.w4 493773073219873 33003497439958634 16115745945878594 196543589907107442) (.w4 149960301552014114 200062989133615106 244536074111490934 127407871733075086)) (.seq (.w4 121534529822589766 170227252587466358 112099288690265002 154321595976848222) (.w4 189224411628244186 172620780892788102 108441011569624474 150379554734540690))) (.seq (.seq (.w4 169239293006911522 147564847848821542 144049395758600294 148414474069416486) (.w4 112805110649653878 185988076370594598 193835970593889062 175995340989990778)) (.seq (.w4 108441050216598730 201751137768803170 129552541079637254 117133940560959670) (.seq (.w4 7110827420483982 147430067643553382 122658087815779047 200062997731675378) (.w4 163718066418424694 170225679503659910 200062997731676890 121497970963061622)))))) (.seq (.seq (.seq (.seq (.w4 196929717062540298 170261684299305702 172372746591869625 83251419318390149) (.w4 172335053960187046 113089364522373234 217370599174769186 169241333158056058)) (.seq (.w4 123185747171939494 130117136015360910 80716228887122722 90570047755195082) (.w4 114635393785203374 144049382765823714 92256299205466662 185988076321050266))) (.seq (.seq (.w4 97182545142290402 217370599158385178 97884462984138850 244536074112405682) (.w4 6792640168398950 163755796498679026 130115512512351558 200062997731675410)) (.seq (.w4 125296809406831478 79168520243584106 105066760767083910 222581597185315538) (.seq (.w4 91273524774374542 102530569712375778 50738830317128814 94792327099389986) (.w4 92256909122144122 150380993504418342 147711456677662842 204038187477831846))))) (.seq (.seq (.seq (.w4 147989332543212849 6825873411997854 239857060369858574 170228243602283550) (.w4 3875647491866818 200062997731676718 113089364521589622 114215934449093414)) (.seq (.w4 118150635684664039 116325785478038238 247351330656685310 153618033104328886) (.w4 121778307742505766 116465861704749958 222583886397508966 153618033121495670))) (.seq (.seq (.w4 244537061901667502 210056930305215598 67346305014502118 217370599174769674) (.w4 222583525599285346 172480356975188774 163748087032481659 102953915984839802)) (.seq (.w4 153054803935431870 200062997731020806 113089364521589622 185988076370594598) (.seq (.w4 67383336232885030 163749289663070313 102953426358571050 152352735776148670) (.w4 147430067643551986 153618033104328886 165970909878229798 5424454744901298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210367427487011894 151650714646289309 210335885086887302 144049395758862438) (.w4 152352976286191618 153618505664762094 131522058486881062 71487588335926)) (.seq (.w4 3588812431360098 247352241222652462 248793365922386014 201751018678586993) (.w4 248757485772807090 100420211674385550 102532936172507406 147708523274372514))) (.seq (.seq (.w4 123188079339180130 255936304565916370 123360070118215070 153618033104329630) (.w4 114634092417453230 97184825640684162 217370599186437286 94228251864666234)) (.seq (.w4 248796157668301350 44410247613844753 35676955446019426 117164730035143658) (.seq (.w4 116884483548186942 29487783125778758 116601986348681462 117308280802839806) (.w4 94653552383692054 67348478109355194 144190133245775986 200065527466758150))))) (.seq (.seq (.seq (.w4 222579874876824438 131521998306872462 185988076370594598 97182545055913954) (.w4 204005622995290978 147567764246958886 71847349426982 32019069448684886)) (.seq (.w4 118152714355672454 117871230756392218 144333842853072998 244536074082128106) (.w4 61997798184422542 115757484199580650 114633572719205226 81421960850115566))) (.seq (.seq (.w4 50457093344528250 97886232513939174 204005623088088482 149960357382918242) (.w4 94228277604850214 100419640480303678 244537061923033358 120790654297249762)) (.seq (.w4 122619592956248418 81453876639236462 117448988129168625 12881059041872138) (.seq (.w4 173882797024546150 148831536949958690 24560244395672994 166002837575240394) (.w4 112099894217869958 147569821558704598 148271451687817330 94228277704202790)))))) (.seq (.seq (.seq (.seq (.w4 153618033121495614 215159898002099374 50739543247100125 102954830906071810) (.w4 121812009283816738 12877877581385086 247350643490623586 100420727089862838)) (.seq (.w4 110693580193337614 81420058057968706 215120633300585570 172516439030435482) (.w4 210057335045949657 172477724212136814 147708497377953658 100420727191837222))) (.seq (.seq (.w4 244537061923033358 111538473368882254 65515841464341287 244257335009021506) (.w4 121390054527536838 219625478569791070 70392440751418 217369155995370914)) (.seq (.w4 111539723194012206 148271451688472674 152352735776149670 147430067643551986) (.seq (.w4 148411132619987126 110693580314711206 215120624751152194 83251525586226842) (.w4 204038698629138246 204002556348799753 37087903927174462 224833495619803906))))) (.seq (.seq (.seq (.w4 117730514744185046 144330935250914582 185988042075082986 147569890164803802) (.w4 98025204777554790 149678826572288178 7991428979560718 152071363746798345)) (.seq (.w4 147430067643551746 32025215454321419 120263909690644018 37090399161883402) (.w4 492759460938742 152493713774418166 243585907179591222 11470176211899777))) (.seq (.seq (.w4 126031397942265022 147708622083001774 152352735767892134 153619467748447798) (.w4 44373406405565222 219626212888741106 240985219549564418 121671413531350578)) (.seq (.w4 500005070767134 200062740100486014 125999092394302326 115760439020159302) (.seq (.w4 113365011169351918 172621983524787586 144185799719457234 247352241222389766) (.w4 112804548045508702 180458662 0 0))))))))
def a17 : List (Nat × Nat) := [(731,42041663164562364150621034198886146106),(81,1761931754399354460280102737627397799253630987),(1794,445704358747742966636616089629),(1202,626470202290479746782290116681),(1206,261363113030068268884072429896630773481502),(648,475423382503537462836688658464),(1224,326702977367219774799952166153721108365344),(1209,3114222524094375124335976669952068734059307074830731845664),(1301,9736190503063110775773284866924640),(1494,3189384983636054869011143677905115464968790022),(1767,2854839790051320997940401521525130065061609489),(478,7084252366662657105937),(578,7084261378817365508129),(1528,77380587579806987081375817),(1225,76473339664137422279090193),(1449,1094415466186273326824185552954),(56,190088477691868672183065505086262439092161963392245776),(1730,102033637324676058543758151930184030742609765544429744510262968352),(1735,5030631845518168320195488616357953),(897,22655215758545646218152506057420232377467570413616),(1376,454312240164338609889823153848127656394276684401952332299647783964536454489079033011739295760)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50738473808237953 104502917443164194 148412270734542238 244536074113585254) (.w4 126319327245734054 129694223496188658 85501977802509918 98025204777554790)) (.seq (.w4 149960301550178482 131523832304573302 148411132619987126 129375546664752294) (.w4 247349277673724154 100419649155042526 116182282231025934 225008073355365450))) (.seq (.seq (.w4 70439641881201 172621416637339090 130259874955727314 247352241200499978) (.w4 222579874862010462 50737945568808078 147567764246960162 12036732979092262)) (.seq (.w4 12036814651362710 162911075329838458 154601821186758154 172619320731308322) (.w4 7953259611230674 149538106263408734 94227199679467518 100419640480303678)))) (.seq (.seq (.seq (.w4 55804495217757358 217370599185255114 97884462984138850 98307835073857314) (.w4 98025204777554790 149678826572288178 112101985990414606 12037953778650011)) (.seq (.w4 85501213301476614 110554560795054834 116182174731930702 222580351654107106) (.w4 242954655342861094 123641643905254578 149960301525667154 172513625788062582))) (.seq (.seq (.w4 38211329754730933 37085481416463894 121390711743119374 172474159312342406) (.w4 149819564136010194 144330694636540070 247352241299853546 244536074082127966)) (.seq (.w4 131522058486877326 116462739223386363 118153749340953338 147848328661634322) (.seq (.w4 144333842853073010 58199639599026410 147708523274372514 172725291533406306) (.w4 129412078496317890 161781215420812898 144330870734000234 147430067643551978)))))) (.seq (.seq (.seq (.seq (.w4 58202594472302774 147708523274372514 120228189742239842 121391132655159626) (.w4 104500069854809470 170644254034952546 200062855993170170 250449153156389750)) (.seq (.w4 217370599156026538 244535889428156538 100140539633831026 92258111716133962) (.w4 121386451040897947 49611483040350435 132928067556509063 2189257620030854))) (.seq (.seq (.w4 60165381613355010 117732417408407698 144051818056195170 92257922825524790) (.w4 129412173072109210 145735134973368502 70375231789106 145034399156863982)) (.seq (.w4 32023201029363278 29625295092121802 83670066822156335 160514698447752702) (.seq (.w4 121390531305736838 129412181575536322 149960310138670782 152211998279536638) (.w4 247352241299853546 222579874862010462 58202594434552078 148414315094935198))))) (.seq (.seq (.seq (.w4 224976337779101798 1760122855919311 15838342700010782 250446859736913462) (.w4 46796574440067887 117872442033116582 151649056918671446 111959564796629806)) (.seq (.w4 144333842853072998 153618982406131946 218184243179100966 29625458238358630) (.w4 144611478193897522 247352241299853310 29631852364140638 38215095593959474))) (.seq (.seq (.w4 36099400072629638 37789198887097878 163888820263257118 39622231008674242) (.w4 149819564104028966 144330694636540070 247352241299853546 244536074082127966)) (.seq (.w4 195028492992580750 199923673152166669 37086164438287246 118152722809815362) (.seq (.w4 224833512799671026 149960301552013838 152352976286191618 147430067643551982) (.w4 114072263460327694 131526645587314054 221309719769810023 39624305378264374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224972944799111542 247352241177822598 250446374263001182 150380993504417762) (.w4 147711456677662842 29344824139419814 103232036512665126 60172665763597746)) (.seq (.w4 221315208873443438 157137002859142242 247352241214656098 92256874830434398) (.w4 110552606429613226 46975150613272950 38211329754730933 38775014298555926))) (.seq (.seq (.w4 170647810290418738 151651505077157902 149818468919346486 144330694636540070) (.w4 247352241299853546 113087259958251614 50739345745578614 147567764246960162)) (.seq (.w4 38217857067883302 198940099871575430 38773180189578022 43981811732775966) (.seq (.w4 15837969090281486 149960301552015606 152352735767891966 147430067643554342) (.w4 244536074082127514 35787779793685646 32024437979938834 73360583068811466))))) (.seq (.seq (.seq (.w4 77479137773163702 172479382114602130 157133459463406654 172759680148246114) (.w4 148271455969674550 247352241299853310 113089364492226654 97186878689577590)) (.seq (.w4 62562317049595298 150380993504413746 147711456677662842 46975150488490150) (.w4 172794503676105073 103233406751148069 147708505997510810 62595250714644598))) (.seq (.seq (.w4 183175121814098785 244534201456204326 123183943180422214 172336703215305922) (.w4 121387992937991314 200059853704072798 222580351618194294 97182717013593230)) (.seq (.w4 50458893051037090 153619497722907358 46940528791722790 207800394169353139) (.seq (.w4 124908380100168798 182190852700179742 70388228889702 2603753070331110) (.w4 218427020608002 29632901431235378 121814242674540594 152634459860042674)))))) (.seq (.seq (.seq (.seq (.w4 92256874830434554 217370599152488090 150380993504415842 46941224580088258) (.w4 148415144119439366 200062989136760998 33327243399732086 3589701453944845)) (.seq (.w4 62564567411530402 132928071848368830 151645126917691766 152352735677322030) (.w4 131523682076661302 58202594434554038 50458893051037090 153619497722907358))) (.seq (.seq (.w4 46975713163811622 147710004847119693 123216046976041907 173042014036231554) (.w4 46939373517476462 97182051148175910 147708523274372514 131522556792606818)) (.seq (.w4 193868306306729271 94228324881076850 2181858527842931 233835339288743918) (.seq (.w4 143521552958953014 29343781387699173 122374976508855002 244535893719193242) (.w4 256463268054633614 118430663240779110 147430067643550954 32018742934930423))))) (.seq (.seq (.seq (.w4 143521432502698883 5136920495723729 119701157323414006 147004801386614194) (.w4 147430067643551726 196963074998308847 112946213153739122 190917118239508162)) (.seq (.w4 112099078176574086 96197026232601690 105063745642891790 101969380685319030) (.w4 115196690251977858 147428469832353078 235528582799757422 131521998306872462))) (.seq (.seq (.w4 108441716049124302 102530037053720026 147569890164804570 98307835073857314) (.w4 244536074112405682 122482751131816038 120686294003549054 179234931743198098)) (.seq (.w4 48630876551220390 122512140597395518 35684420207971886 200062984838514402) (.seq (.w4 222579874876824438 244710728941767746 120685636895709421 147708497358166314) (.w4 48630876479261762 185434174 0 0))))))))
def a18 : List (Nat × Nat) := [(607,190088477691868672183065517465662831873876881238654992),(1528,9335124470719900180553),(1212,2832539045850299593698570397504322592122970128),(1598,345768926495397899621850241075571124084769),(742,89728021779202651341468235796357333065),(56,72541379050647406191845409),(353,9372063014103301496897),(1035,470617953872552310905776081316924628338332943295952489465735849825778911903195147),(947,345768926495397899621850241075573741396033),(1783,705084008051289275974769700185227009433611),(281,190088477691868672183065430802000846517099689423511584),(271,11048655427290631815139858375853217436231064446828772103127051),(1227,9372026934177783767105),(444,163214320821975359319015571),(333,42208120932367486584608946456269234241),(1180,5665078054477874481028171014460167428815560851),(253,2029582896780494529674985989763402607137849356),(224,6715326492394029326399),(1385,628950013296767939052413984833),(1273,46588208379342475545322156166490001925013181513756),(1738,14025750598818739328356343395762443380453449572172679523446430984441135116),(724,347130055841372346619242725624063621283868),(1414,85903671635246081063674573124549091339)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122512140565027317 109425817519590958 35684420196439266 247352241222258690) (.w4 250445236216205406 94649330428876770 131520911696796454 125326800178545655)) (.seq (.w4 79308145335405978 35680133896539174 247352241247423314 114071185525510238) (.w4 116041415723781130 93663738458346474 153619557803558298 97182124164976806))) (.seq (.seq (.w4 147708523274372514 194995159605907554 235528200637319742 188061558769127578) (.w4 125294124993547154 224517219705625706 226663465318943058 114074526906910434)) (.seq (.w4 147710627653158630 131522552497639522 255653226590080114 35678845334781998) (.w4 200062735807220562 250449153156389750 112099305809319906 94648900914185802)))) (.seq (.seq (.seq (.w4 97185186489375270 147708523274372514 94231211045490786 633530258001562) (.w4 35117682017507602 224547558195661126 247629519973059934 179232801452920146)) (.seq (.w4 215124893950744758 179373349952752810 50457247965840970 149960481939458782) (.w4 50738830315162302 94228251864668194 235527002295307330 160518104224829594))) (.seq (.seq (.w4 179268389577759526 17525216766924405 114916696890873002 104923088726097970) (.w4 188134378867461158 6686102291547121 114068694447489754 73537306977665755)) (.seq (.w4 104218444633018902 126596521158053422 106190062178075842 179230095649608930) (.seq (.w4 15834056427770322 148271460278145238 247352241222389766 250445811741823070) (.w4 109989149716846562 75929835718641714 179373349941873106 50457247965840970)))))) (.seq (.seq (.seq (.seq (.w4 149960481939458782 50738830315162302 147567764246960162 92259374396934774) (.w4 149540769127799590 80860422741003438 106193287738362402 105627438758692594)) (.seq (.w4 96760444238500842 194995159606299314 66783294788536934 97885356351097546) (.w4 147569890257601954 149538106263146610 222583525568090278 92256299235741966))) (.seq (.seq (.w4 114074299397246618 80856146013885863 54256863912692667 197530856854325938) (.w4 99433481597294258 88455055556938294 108582294524069286 222579874958873618)) (.seq (.w4 90004671168449142 244535399752469570 109848008592890751 108158312478874266) (.seq (.w4 153619544965057550 54260328707099874 96900567684156082 50455942290671714) (.w4 109848953395938718 99856063426927142 131522071336389118 109710499755957030))))) (.seq (.seq (.seq (.w4 35680297105296278 110411448210884858 235527672267869410 131521998306873466) (.w4 244534132741969890 253264430026689486 35086140929674630 122231485910548654)) (.seq (.w4 244539114920023290 6967590163254442 3734540673417234 152352774325600266) (.w4 153055469734793222 200203576350015698 110168219794217846 32023312852911077))) (.seq (.seq (.w4 110130634604481830 7388969402306578 250449823171674162 11194740021467106) (.w4 4996363381179378 3734540673417234 152352774325600266 152634210791918782)) (.seq (.w4 113087071102113334 245095406594003198 118293533522199262 4996393660910650) (.seq (.w4 351863081337002 105627928191632506 247349608340850930 152493718076854278) (.w4 194995292768373902 199917836293934011 144189226981326914 10243151486457398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 37225377082707001 40321296856842554 91272704528553470 113087221330025334) (.w4 114774903025114062 76498342290232742 175431867055278966 148130709904889138)) (.seq (.w4 244535399802409070 113930392101525474 60168199200869435 148130718570713590) (.w4 95814507826055742 133074470154866141 196963019281727554 175434074679348746))) (.seq (.seq (.w4 113929919726685242 189787941352707050 60026808761128626 239607362853472646) (.w4 52849707961355110 108158312514127262 147568773527178262 149538097673212018)) (.seq (.w4 247352241186869414 153621761138561118 131521998306873466 99856750734285774) (.w4 105626730086205950 255334778357875702 126456694362276682 95811552912412038)))) (.seq (.seq (.seq (.w4 37226124407013665 211125570175982 145599041479050362 111254605984242462) (.w4 186128766649044134 180501865582630162 90849074623355546 50878373763418326)) (.seq (.w4 93945144709940642 96056254399842922 58620709498588230 149538089083145146) (.w4 144329779904712870 113087260057604330 250446374261166202 99856750640175074))) (.seq (.seq (.w4 35680198373607934 12740355870660006 12318190671593814 249003412321013026) (.w4 53167600014788070 50597989749822453 118292751672608866 92256299203891354)) (.seq (.w4 90004671282876058 179830746915214758 93807052977279977 58055770919341074) (.seq (.w4 179794608983311998 148130718390357106 94227285465829530 117270602201632410) (.w4 131524669700905334 249076962618317606 32018850200884257 241016773708156518)))))) (.seq (.seq (.seq (.seq (.w4 25691337005796910 1760122701945470 229333358737558938 3737143538552070) (.w4 492922692239618 200200299141070858 114212425428439082 152634455557869822)) (.seq (.w4 147430067643554342 131521998324439222 114774903025114062 40223199984814590) (.w4 99574180422944997 148271464612169554 48632345495047118 34692957098017770))) (.seq (.seq (.w4 32017995602924474 54682327510586299 112666396094565434 60026808764143282) (.w4 102675310011681158 52849643527932446 108158312514127262 116184313623940118)) (.seq (.w4 116041282753860538 144049395756896414 222579874958872582 94228277602226446) (.seq (.w4 99856750656424510 194995035191839230 200058393421612022 250443264756226934) (.w4 144753528829482978 200200045702747774 144471827245502506 7111892598460418))))) (.seq (.seq (.seq (.w4 202631298068190774 97322371984333465 247630954483354654 235528763187858050) (.w4 92256299235741966 90004671282876058 202558044048399142 114778214342925222)) (.seq (.w4 244537336778394390 247352241082139766 215124893873016926 202594983938528895) (.w4 200059647538566074 35680404441602934 194994536797373558 29632703926962750))) (.seq (.seq (.w4 219451112597560270 123641609567929498 122232967736007590 41869585328314770) (.w4 351863089463802 123360851724403834 144330690345244286 147430067643551978)) (.seq (.w4 215124894052715742 53129628160298174 131521998400719358 249035296144857894) (.seq (.w4 222579879064308666 40188015514946326 352185357241682 40321309775823986) (.w4 152355879662850090 7006094716243134 0 0))))))))
def a19 : List (Nat × Nat) := [(599,1262775918427262341468025970847),(1610,2843689417452522105031888133187546648104411165),(1336,5687381521935360754088831775286434613398569177),(182,3083107018648047995711056634961945),(1385,76473339794759403658879041),(1759,5172640918530811520652017673592905),(778,10364942733359268114249674831061065),(750,345768926454761275057118494563870557347872),(72,30877411332041496820471895286654572685454186119196),(680,345766765789871845995565385634605458530349),(416,5829855755254045614109),(840,5829873772406837354529),(377,589322330480322832630591660105),(1277,5132038951145776782298211506724897),(253,5132038954774362179690063270060097),(285,626469598528672312859208261697),(1769,42041663164562363966077032268259549242),(1262,23112648708030991442627213022140041799395466010653),(375,2854842515467842281430046181537616704543113289),(1439,2821368250492064385086329714373505541076131865),(49,2821368250492104959810568563302088996217421852)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 6970223070610909 40181641881259674 119841340785590471 6972688389313466) (.w4 90005637536089574 40181641927398822 131522552319082695 249042796160517599)) (.seq (.w4 52850150396726558 194994536840894646 6967731919985446 175712019283875455) (.w4 17804570182225146 144049490149834858 247352241222651910 177719714534854750))) (.seq (.seq (.w4 44831588206314649 211129871303842 117874400337002614 353065774681602) (.w4 116041282753860538 152352735767762558 115901820869219894 114777986844530870)) (.seq (.w4 244537336778394390 3700542754980982 145599685576951086 6972688392195310) (.w4 247352241222389766 114777986844528734 29349917795521958 41453871158067378)))) (.seq (.seq (.seq (.w4 15557447599063566 119701084499411850 44825098482684274 39758484358235298) (.w4 492750873756186 3870283077451798 221309805668794486 144049490243162214)) (.seq (.w4 152775193046224898 115901820869219894 6227804817919118 166282238017082978) (.w4 43985827416310242 4574163808879774 31877515888230402 117871196396919486))) (.seq (.seq (.w4 247635210809442462 111822933222825058 153056427507908806 152774948232957950) (.w4 115901820869219894 131521998324439222 99856750734285774 40188015612725758)) (.seq (.w4 116319910043877575 12455665114186079 97043555556491614 80858624179111326) (.seq (.w4 6969926782490998 148130718394549238 40223199925705254 113929584612545633) (.w4 56934350716213738 80011875718859658 58478198133163422 106329640143098358)))))) (.seq (.seq (.seq (.seq (.w4 149538097673605226 99857777139060902 117305076762839427 108722628353100683) (.w4 58477979089836106 249039922789418618 81419808922213246 222579874877476970)) (.seq (.w4 194994536840891562 244534201472455830 94227233924252790 47083391157374618) (.w4 4151762349659646 47116523759403110 116889835141532945 116180233468972310))) (.seq (.seq (.w4 197812056997825702 80012580082617474 50878159013223066 161779523182855794) (.w4 147847976440372094 247350712209707122 113087260057603294 114777986844528762)) (.seq (.w4 40183961154685438 92255599121468590 99857261722802982 3699877162718630) (.w4 145599831605839150 111258501551033606 144330690437777386 92256299304816874)))) (.seq (.seq (.seq (.w4 99856750761676442 178388469994329510 1618874316164478 247352241222651910) (.w4 242564653012979806 178388363634350782 245801500296809538 59464550364154546)) (.seq (.w4 53415393786660254 111959564793744478 147989976711760258 113089759662906230) (.w4 250446374261164662 90004671189424098 85677367205500326 180816158225272205))) (.seq (.seq (.w4 57212973909870145 88455051227499522 97745142770632094 106049041197501126) (.w4 115198996574702658 148414869236289642 99859813078862454 180780724771294310)) (.seq (.w4 92259374377928166 131526645453494646 89864019670895323 50596679745079770) (.seq (.w4 245800984883167930 149677301728087114 229335158304215134 194994536827651558) (.w4 97784832663030334 110408802444053153 50457346750094154 235527169790773802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112103974565775990 194994536797377554 244533999718566462 175713675954196122) (.w4 111253732993633482 220468988662715190 10766652088195842 41453888334400902)) (.seq (.w4 97745684001785354 235528582830031290 113086108936377910 99859813078862454) (.w4 111537880500472934 90004237340318070 200206539813620286 41869946111591658))) (.seq (.seq (.w4 71788268158986 152355879685260394 13480019180588222 114669607417744741) (.w4 34976184392292841 222437118717004966 183597355870001734 80152797983478582)) (.seq (.w4 56790533732633598 50457089009452586 99574798921828594 189786515471272702) (.w4 147989989596399082 114213048227270774 94228277602225374 112098635781180586)))) (.seq (.seq (.seq (.w4 90003245260147662 244533999718566462 99612908267966106 54398700747561053) (.w4 97742595920298050 17804570122458130 40039826215732210 152352735767760938)) (.seq (.w4 115901820869219894 99856750734285774 90004237340318070 244535399750243750) (.w4 121527188529384207 85645760362908430 194994536870382142 43418572873112358))) (.seq (.seq (.w4 219485033004729498 43453603726557626 124769609599747437 52427482757011122) (.w4 80573751947888170 126176950305884926 19493235245647058 218213495036641794)) (.seq (.w4 144330690344845514 94227199568058918 99856750656424510 40188015612725758) (.seq (.w4 222580291486026114 147430067643547698 215124893958603594 183173386633773495) (.w4 50598977592295866 117869950797289618 60307635257021590 1759689018247814)))))) (.seq (.seq (.seq (.seq (.w4 152071372464000382 247352241299852462 92256299202842718 114777986844528282) (.w4 244537336778394390 15448552872021094 126172668006040889 249039051037413746)) (.seq (.w4 185425238046874494 229333594914752762 144048304818291126 222580837042558518) (.w4 131521998306872462 99856750734285774 111682659697232382 166246629572150390))) (.seq (.seq (.w4 15552546916336370 116883456935269250 80861244287031998 185425220867001626) (.w4 147710992734816234 222579874873674926 250446374261164662 90004671188768738)) (.seq (.w4 71595061353254 41870487306175594 40039826177987118 114776071070224426) (.seq (.w4 200062997723551142 113085185518410614 110414148487057662 43420476647610010) (.w4 75512437860668346 115904509422538854 244535399750240886 35536802165758926))))) (.seq (.seq (.seq (.w4 3734540674859514 152352774325600266 200062997723548862 153055469729946486) (.w4 107455471160035427 50878635808201370 109144883690145182 94649197278857906)) (.seq (.w4 147708497410198594 153618505664762022 99856063426924666 200058814518725118) (.w4 61580294187064182 85639232009209954 40184566772733350 121809264696138395))) (.seq (.seq (.w4 54396304321613138 144047123631119002 92256960659789366 99859813078863514) (.w4 85639988105120254 17804643054589498 37226287588508838 15415198156128274)) (.seq (.w4 194995292804029302 35079956111233030 35152668956628546 126456002791151341) (.seq (.w4 144749578473898894 53133635279850894 116882537793781970 147845867648126442) (.w4 250446374261168310 200206539774957538 5981620313588030 1137093181582))))))))
def a20 : List (Nat × Nat) := [(375,347130055922519313474242638626431777620041),(39,190088477557974356144422604385146864240008796297109516),(87,5829855755259347476513),(285,76473339664125877406998593),(738,56220880445315863265361953),(1284,52594103027006021654921249),(814,56220880485849909179138081),(608,76473339664123123661807649),(308,149756985948151461314877323948229010555755946144143137775347277835),(109,76473339664123126480445505),(351,76473339664128626186068033),(249,1961808328312764030399419153435271107421620496743836893205),(264,1796422020502233478355362807092127053395993813234199913682209486274571)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3734540670534777 15415198155866122 144332245092471018 147430067643551986) (.w4 49473898039150978 106049041209394211 215124713579285122 57037104533673382)) (.seq (.w4 128708244941768846 226802008078883518 198651284892356594 35121809553818494) (.w4 171495374941918738 144471539502613322 92258077355741186 215124894073163418))) (.seq (.seq (.w4 35536557297044582 633471174508802 39758342621824122 40039826177987118) (.w4 152634210752204842 49473898039150978 147428624355361826 114778970173150778)) (.seq (.w4 109571729395389862 222580351593287046 109571729289878310 147708411516884446) (.w4 15418217687879322 194993299831980926 53414679707359202 147989989546985138)))) (.seq (.seq (.seq (.w4 257305154675347682 222016946267816846 200062847369020906 157457613689000030) (.w4 35150091840067721 173039763544541889 35117686392427794 32023312851213058)) (.seq (.w4 152212105526576214 222580836998516974 215124893933177998 200201690777062166) (.w4 352120779374910 633471174509682 39758342651184250 152355879564021802))) (.seq (.seq (.w4 31456338462837950 90002850051065522 244535399750243750 55527293673838095) (.w4 99014889746275430 29625466961330422 119982447781543986 144189965741528590)) (.seq (.w4 99859813078866102 4996458048457830 70826195746834 60306973832053866) (.seq (.w4 131521998302938230 3734540681937954 152352774325600266 247352241222651910) (.w4 15415425857163358 244537336801462658 39055630156336231 61579426574958802)))))) (.seq (.seq (.seq (.seq (.w4 37226906092768358 5981495878944126 11189714811945066 40041045945548818) (.w4 85639232098735674 194995292745958518 144330965222887530 247352241222652138)) (.seq (.w4 131521998324437086 195033539579157286 40217620698044049 148129790860791045) (.w4 87753129035729283 80996784835728126 165158867834048014 110837869686361538))) (.seq (.seq (.w4 152353002151940210 113089364526698734 215124893967911486 90004671187719590) (.w4 165124041233073642 80575998215127426 247350068058987538 152915934837018878)) (.seq (.w4 215124893950744758 90004671187719590 80997084442499878 82825564645689798) (.w4 151507533508187922 61856305864445378 252838280338807250 14430589830628842)))) (.seq (.seq (.seq (.w4 211447685906858 39759558083936258 99855994755286130 114212979506482366) (.w4 152634455557869822 92256299202844854 215124894073163418 247352241087124902)) (.seq (.w4 44090642968023134 113792910132969478 129414629604000946 217234813799044414) (.w4 238059349257689550 148271511818013774 235528853386760354 113089364521588278))) (.seq (.seq (.w4 250446374261164662 247350540414684298 108439937814171882 217370599199935178) (.w4 97884462984138850 147708682123940018 244533011766382758 49329780520420915)) (.seq (.w4 200061528831757938 250446374312549238 97884463078512610 244536074112405682) (.seq (.w4 173008651912679526 126740449894007926 240169965056362226 111536162596133794) (.w4 131521998306875574 215124893847066022 144612173915292674 147430067643551978))))))) (.seq (.seq (.seq (.seq (.seq (.w4 217370599202949834 150380993504415842 147711456677662842 2186457433215142) (.w4 42293120851022411 200061941124500754 250446374312549238 150380993504417762)) (.seq (.w4 147711456677662842 40186210669793446 62561385032781034 117311961525327790) (.w4 50460228736847114 151647630867366914 149960301551882418 152634455557868718))) (.seq (.seq (.w4 148411132619987126 244535399750240886 215124893847066022 147430067643547850) (.w4 247490465080381454 82121864417973554 52709155148729186 50738851810708490)) (.seq (.w4 36105799480185418 147708497409016258 152915939124252838 113090034542254630) (.w4 1763232339136634 247352241087126478 257305820407468126 238061044860027818)))) (.seq (.seq (.seq (.w4 163751634673933178 145594153622110314 144330965222885662 7110694310318314) (.w4 144612268493706806 128848643300955455 144896509320560874 147563327578250106)) (.seq (.w4 7114886057892022 191336019317954102 151651208741982418 149960323113357582) (.w4 40039826175758438 144612418817560618 54538427941228550 56545802242557510))) (.seq (.seq (.w4 56513349412263649 181344074124037422 96197550143508786 97044736845223174) (.w4 91129969747233386 88455055520106038 108582294524069286 80437395243864246)) (.seq (.w4 125330115724778094 352185305730542 151649086930355314 144330870735310950) (.seq (.w4 222579874958872810 92256299235741966 200058556820688538 111538872737799030) (.w4 215123201769411902 43981949060153663 41167006022435970 238064090879036926)))))) (.seq (.seq (.seq (.seq (.w4 235528853386759662 111538872705814170 247352241114120642 114778055378014302) (.w4 244535889428156538 39055660389011479 94650979817134059 215405990986583666)) (.seq (.w4 183310623680430402 97183657380354522 15834069301527970 191336019191073982) (.w4 144471539502354642 94228277602229030 194998355207065242 147430067643547850))) (.seq (.seq (.w4 172196286767403022 29766496437732498 232431335773900306 196547498361554238) (.w4 113089364504286866 1765169404119614 250446859736913462 109989476168046562)) (.seq (.w4 50458893051037090 148411184156576478 149960301638521102 250444063617750335) (.seq (.w4 117696147486609422 16962374225957854 213289572824449870 47221849088527622) (.w4 102528800190831214 217373639984614110 143622673440771262 202310687254712310))))) (.seq (.seq (.seq (.w4 9218307635217514 147567669760557306 152352735773266022 148411132619987126) (.w4 194999252744473150 147430067643547698 43809168056982478 213291256479027254)) (.seq (.w4 79026008932289434 113787167797611774 163748319178722566 44402954675750298) (.w4 353392147759214 36950224410312718 198938570962961438 147708514619430458))) (.seq (.seq (.w4 144049490248274038 152915939131854850 222579874862012966 148411132704657678) (.w4 147430067643547698 180042902166117326 165159250139613330 164171188567346726)) (.seq (.w4 15276866008846922 352949688271942 3588919769759750 215680267616714850) (.seq (.w4 129552455141099814 152352727186214978 235528853386760430 113090034606476510) (.w4 250442414397000310 146478646308444130 0 0))))))))
def a21 : List (Nat × Nat) := [(428,4827728531294804716973998524751945),(1118,154914516972137006326790162122641072443183727221407760),(1385,9335124470718154743873),(285,37388736347843098364438340996142989328),(608,344405304644094885609623252834632683962384),(880,27041058844571192612108172039368739185800502190153),(1796,3300910503487694410657735807756013948296634441),(396,2821362805974944156179047079796819167579471884),(1651,2821381867271388864421975709130250554415071305),(1170,13293780975014767625883149296700850187),(1515,23112760256687217577233409498964963606055461920784),(1758,21103806890245708731631935239944880142),(401,40926595545766997122811962068162157195410752929816),(1530,26126282132229296916867212430741352682669513752580),(1029,2821323331226113333705430908661306641254563852),(1076,42041663087786203215867306344647483421),(1040,862822383465052143291373428180730315070864715750199797136498347991069)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151508405423116353 3839566667385934 198939021862175986 153056487617400058) (.w4 200058393489510642 215124893982727030 42292952195764434 44409306975503506)) (.seq (.w4 37090961759077794 200205148343438526 247350643490098690 131526370638237938) (.w4 111538988669934374 200202579783227423 150525243191171958 217229488070658286))) (.seq (.seq (.w4 244538178611384386 1765169404119670 250446859736913462 43809013378914274) (.w4 104501555839435954 29773308266874610 109987886903139234 50738851743203586)) (.seq (.w4 217373639937818634 200906267207599130 130258543581140502 147708497438510670) (.w4 152211993984438438 131526370638237938 244536074181479646 1765169419848846)))) (.seq (.seq (.seq (.w4 200058556793297870 146477164675406710 175998046819390853 102528800118606510) (.w4 97883174507711178 110693090613855650 130118441701540090 202172904568329874)) (.seq (.w4 200205208434580402 149960301548211830 152915926239481854 148412369535441446) (.w4 244535399750240886 215124893847066022 146437427641778378 200942448207926838))) (.seq (.seq (.w4 33004244559925581 249458330055409678 2326676312495638 164491438723896886) (.w4 36380686046009053 775169690140738 215686499477952746 76071277540871446)) (.seq (.w4 198798829919865122 8514869328809510 9218651268257658 150519854045528202) (.seq (.w4 110835790869760238 146437831229773390 153056427507781842 235528844788961278) (.w4 113090034606476510 1765169404119670 200058556793297870 86874839430667126)))))) (.seq (.seq (.seq (.seq (.w4 24807193224480926 42573521916330258 82687326830137714 87329829981194530) (.w4 147145530273237414 46377066663088218 124768278215985318 25123069793732618)) (.seq (.w4 213010039097851918 119700830956228790 147567738475843170 247352241222914294) (.w4 94231211166863454 110831135015505010 38498331415776922 49333696278535118))) (.seq (.seq (.w4 185426625327598866 117308246411380974 50738546795023610 15836508842955330) (.w4 152776653422398654 222579823337476194 92256299235740814 200058393611931290)) (.seq (.w4 112105052506626934 130503499349295438 16964865314593246 130394539427436790) (.seq (.w4 97180775616283278 50738851718564058 37090961898668046 200205148228616642) (.w4 147567918848871734 113087259989971046 131521998306873466 247352241082145574))))) (.seq (.seq (.seq (.w4 11755001452367966 83812415099277559 47224519486049918 149960301552010242) (.w4 247352241222389766 148415144119439454 97184515514404878 147569890334016930)) (.seq (.w4 92256299235741798 252806807898230426 70375200588186 114775864934466670) (.w4 144333842791471566 144615231913267434 232469097275395662 14145416845922933))) (.seq (.seq (.w4 33007964000817486 41591344589901822 97463689343304207 93382654340963122) (.w4 52850270611376818 18510963403721346 19069970475192350 198089236778516490)) (.seq (.w4 114774469132095530 144330870735442018 153618505664762090 131521998306872462) (.seq (.w4 222580269883136806 144613775796928954 125467541968977970 81416995754154446) (.w4 112103974474812526 247352241262104786 50455090912137310 50738851918711498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196828011181969622 81420268624874990 247350712209707106 244536074116075526) (.w4 112100826354749562 151508568536187214 19038377968997798 183311134782195014)) (.seq (.w4 7107314059642046 144892810198221250 113087075200337086 147430067643547698) (.w4 144612277074992078 125047618540834839 91129269626934962 123780173721571926))) (.seq (.seq (.w4 150520953657822230 118715638472971658 152353002151939562 222579874881933550) (.w4 110833587518639246 108621619227725466 108579446862184973 211692509528474)) (.seq (.w4 39759558083936258 151649086939530354 152352735773265942 113090034542251230) (.w4 7114886057889914 39059152227210806 144928841850362478 211563659988417)))) (.seq (.seq (.seq (.w4 39759558194298882 90006067163498882 247350656344460054 244538178650050566) (.w4 185428148941198758 55803515835976938 238061883305693398 11896980087704886)) (.seq (.w4 1763842241134926 144329779814010982 147430067643551978 92256299235741966) (.w4 215124894073163418 48632628872058278 1625063155499106 152634477035853990))) (.seq (.seq (.w4 244535885225989686 213113226840181902 40040049549180938 207380191773005370) (.w4 238061131604755370 48628206045960102 120685778626351286 147708617673739646)) (.seq (.w4 200065527466758150 244538178645465974 215124893967911542 53414731358770598) (.seq (.w4 119981227909514942 222583525599546726 110838234671417974 175575867619380890) (.w4 76776068845602170 163748452211299478 123221883908724118 183737775511506314)))))) (.seq (.seq (.seq (.seq (.w4 114212988096419882 247352241222652158 82404614888427614 110833226793818022) (.w4 109853205366377078 153619497777956254 244538573782718122 194432599535750810)) (.seq (.w4 97884462955170714 145596661989576882 5840814109694354 219902430782357506) (.w4 203582787823014446 217653946739525338 50601627599051682 147987923774542006))) (.seq (.seq (.w4 152352735776149670 147430067643551986 148411132704657678 112948399495907958) (.w4 235530137577395882 159073140877364302 94789230347093486 123361002125037995)) (.seq (.w4 147988851369251242 131521998306875574 147708617751337766 204388537755440550) (.seq (.w4 217376801206113586 50738856045775382 159387020241601950 128848913703045450) (.w4 147567880262977834 152071372463607922 92257952867228198 194998355201560218))))) (.seq (.seq (.seq (.w4 2181433455841491 60170273655816290 152634477035850866 117445483545955470) (.w4 200062353571780982 125434806706051958 189791832514957970 97045131982607862)) (.seq (.w4 50596675492055266 58055989962933674 82547474039637630 255649697128714374) (.w4 128849145690917114 147708514619428970 147430067643551742 92257952765253814))) (.seq (.seq (.w4 229337688152546254 195030988363075794 215681422866186345 129552596909363242) (.w4 108726343438374282 58198346654090658 221874825881388670 110832642759006022)) (.seq (.w4 92258047362799014 147567768541923958 153059567129006194 152634455557869566) (.seq (.w4 222579874862012966 130923865072671526 56368998843520818 131384379029520742) (.w4 95953531713817254 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1168,32070607194800364710805530793683968029),(258,10668889157730932158201400280719371),(514,9087153386073669998002997623398464),(595,344403144060337577191202517960835856318528),(303,236859459136031421568384294660069264695307),(655,1139541561366962249),(1076,10060709060650878457695662404141132),(681,85978138493747164425918522023439183869861250565455889981889508706853887258135950521715397264057752873901480768736569607762042888)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 79593442739948197 51300547625423106 50456556433507746 250449440837273246) (.w4 234682293770720910 130962389864617642 147847555601600798 147989976711762018)) (.seq (.w4 152634477004656758 147430067643554342 131100421636952334 80435488345230506) (.w4 207098905846550098 161043568774942718 50600257486262442 203161094994068890))) (.seq (.seq (.w4 204142619569620622 147427039642717602 144048304835465318 214030016609851942) (.w4 163329001382283725 130958747711246886 213998964061703666 113090034536747286)) (.seq (.w4 131522565261037198 120970663852312814 153936023873591038 52567159305343517) (.w4 209067083039967046 71425901067176390 110834253227562918 227046933945190638)))) (.seq (.seq (.seq (.w4 37789353540522038 493773101401314 238766167769153538 114493462247447154) (.w4 151507344443643222 79030136430990570 108159892995904330 50737898293234138)) (.seq (.w4 88033981220455846 149538106263538110 115901988284731554 7109697838976142) (.w4 247352241082666350 71428108629381214 147570049151473406 114214667376990146))) (.seq (.seq (.w4 153903751631146650 92257819638042726 42575781257713143 181624389576755198) (.w4 147430067643553270 120966325918436522 207097393927750570 213995854524780114)) (.seq (.w4 131522668423088714 147708690798680870 197844539740720782 181657920304122313) (.seq (.w4 54821978547098877 94085981090547230 50878206258906682 103093343446043090) (.w4 72693565043051358 250447903305567006 147430067643551898 120966325918436522)))))) (.seq (.seq (.seq (.seq (.w4 213995351943879318 203016006765447754 128992228228403478 147567270415243446) (.w4 107704777978087998 68049876449691838 130960856542283166 197809368194288862)) (.seq (.w4 150946718006970846 100420894677338110 131522565347675270 128988959792368810) (.w4 244536074060107774 188839028380342454 131244921361468729 242561076258734402))) (.seq (.seq (.w4 71989877611895426 110834253256135602 2325860088875246 33007440227931702) (.w4 147569576651460082 114214667376990146 153903751631146650 82264968338542694)) (.seq (.w4 92260216227829238 71989292323409918 150943359464446926 153481027937571026) (.w4 88738287186018798 50596679741671310 82263739937786306 213993530857166326)))) (.seq (.seq (.seq (.w4 153902639229897290 114213035340664930 115901820869219894 131522565276900134) (.w4 120970663852312814 153936023873591038 50462032543684569 92537082752341622)) (.seq (.w4 3451901844979714 249324073638887486 60730113977816714 110837092236857622) (.w4 114213035341189234 131523682076661302 128989908945017638 153936023994960446))) (.seq (.seq (.w4 202980299414639289 67628196480358630 95496065993872062 91554651940657890) (.w4 68048179874171906 102389643119363482 130959056958723890 131526731410640994)) (.seq (.w4 112102106142674574 150098994588224646 128988959792500926 244536074060107774) (.seq (.w4 238165929984727222 83953745176625218 109848021517274278 108159459235137766) (.w4 73609397341206 163753434266275478 152634477036376178 131523682076661302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131100421636951262 153900405831175762 48029956906617406 198938540961763354) (.w4 37085825014766530 7108220267462658 120967618809764110 61152287781881218)) (.seq (.w4 114212979557603990 247352241214918658 113086108921565278 92258120284573326) (.w4 115197076739526654 110412567938697882 49052012050058230 99996448780651162))) (.seq (.seq (.w4 152634477004655398 131523682076661302 131100421636952334 153900405831175762) (.w4 95528991296784958 39054878534212365 60593559785901474 5840951546152650)) (.seq (.w4 224833134842549898 131382450617782798 110693404096269962 152212264539589862) (.w4 247352241222652142 131100421531701342 144047634826071658 152245692396932210)))) (.seq (.seq (.seq (.w4 162623071915021317 60589002825600418 147710189742261962 131100984156298102) (.w4 245486328076636158 251008783075445370 218122198128654 3594383090454002)) (.seq (.w4 221315067215020078 152352838820106766 247352241222914290 244534923045441630) (.w4 222580274293574798 144047634826071658 162660266535226482 202315055204603049))) (.seq (.seq (.w4 50458081183861290 102248678006654366 256078236055833438 114771904971217106) (.w4 36663329230098474 147710747868200962 200062997731020806 112101410374359926)) (.seq (.w4 131523578889046598 188378672305051795 114776676854467422 241017392058797554) (.seq (.w4 144326627205389250 92538319742374122 147711302037736222 60591236102557326) (.w4 221315895986031982 95498028885152270 114215934449356394 200062735682047642)))))) (.seq (.seq (.seq (.seq (.w4 41412340019567478 160370889834955202 17522893228284534 144326489742180778) (.w4 130959288889183454 239465813543289674 119135591832424550 120965750346026402)) (.seq (.w4 162628921819727562 131522668461756646 144047634826071658 247352241169439694) (.w4 199917934052347998 122795337638282258 221315896152098490 95498028885152270))) (.seq (.seq (.w4 131523583168417894 153900405745982246 188344859134724670 7677780275825846) (.w4 175432403937985950 130959611114231602 149819619894825074 200059441563503790)) (.seq (.w4 150660600308633694 39762783710943442 92680040712838006 111541767530945318) (.w4 92257819638042726 32023879646613667 199956327826523154 161075870147217925)))) (.seq (.seq (.seq (.w4 199921349617193650 47221999506359682 148129610341882518 131523583199875174) (.w4 198937136457915174 39762783710938130 92257424520846198 127970134487928830)) (.seq (.w4 50461813481609438 57635375232257682 119136747144419066 12877877702233454) (.w4 49614962003220874 147850098122888274 131523840902631538 129837125618699406))) (.seq (.seq (.w4 200059441445146902 150660600308633694 145596434457628862 131101619935446122) (.w4 203021289595801606 92257171082252450 108303464287014910 160655173754489906)) (.seq (.w4 131381814880438610 147567003987810698 131523707753664626 114778214364683046) (.seq (.w4 152355879586697258 144330690293337742 116181285624519051 120969246480861434) (.w4 147851751829209442 147428624487485554 230074545531719322 0))))))))
def a23 : List (Nat × Nat) := [(1520,4827728531294878585015636008181790),(1290,236857631183880747439790403572294620520459),(1093,1139541560561655881),(385,119691183138595673304309898),(678,1139541558414172233),(1420,10425475487314911947048559061770271),(1064,18964392449330893693001),(1634,25812993399508767475180224763025328192623514457230062666399761)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153900405831178633 247347349248346778 144330690329514218 114211287290943114) (.w4 3590255512820107 223702630882803946 114493638481608914 73960850988538594)) (.seq (.w4 110696410565772702 203020847198571078 150664083482415266 198936883040819410) (.w4 114212979402671210 152493718069514494 147430067643551986 131100421636951706))) (.seq (.seq (.w4 153900405831175762 167376631227157054 8240786066704390 122793825816351498) (.w4 223707359678370682 188384517761469806 50597203749309442 150804825319738206)) (.seq (.w4 247352241218326642 129837125618700382 149815058509926678 92541708401838878) (.w4 144048815901842214 114213035325590078 222158903638137031 175997866448590870)))) (.seq (.seq (.seq (.w4 51020648896596726 88878444991415714 158545464387242958 92538276678670534) (.w4 149960357382917770 244536074096676014 129837125618699406 14992938494791958)) (.seq (.w4 239291739730411522 32023072316002594 49615327026286066 148132402207331194) (.w4 244535399802146918 153900405745978510 149815058542691306 222580274270505542))) (.seq (.seq (.w4 50737683563220990 114213052525906398 125576055297477182 227787372374726554) (.w4 153056526156370626 147430067643551986 70474114207338 100001628456947874)) (.seq (.w4 244536074108341842 88877272306358454 92256909122670858 113789288518357146) (.seq (.w4 125610220622777538 92677150221599958 79732943450610326 106331856197060002) (.w4 148271451688472746 152915939096465562 131100421636951706 153900405831175762)))))) (.seq (.seq (.seq (.seq (.w4 71711055612478 106365180872822946 1759444101431529 175432773303471522) (.w4 108440053871876834 147428624486043762 8802885633117850 224690885714317502)) (.seq (.w4 106333995148315850 163894914888702758 129834840798987650 149815058542694678) (.w4 131104518894193806 206925042276043326 206994181589371130 148128618179922113))) (.seq (.seq (.w4 12039975594070134 114349236343508102 226802210000274918 244536039756075106) (.w4 1342368512415370 183030325524627534 152634472710603994 200058565184524294)) (.seq (.w4 49614966321123422 153900405761448598 113087143886259426 92257424609315398) (.w4 12036801710100478 180393752553395206 147848603505330213 126914636617289846)))) (.seq (.seq (.seq (.w4 69315650504689605 124204271661159242 180358963478598738 148131955354961978) (.w4 120964947144675446 128988822353417978 115200491256617142 150662932336808498)) (.seq (.w4 53272676347091154 147711302079417842 43985161778695822 144047643412201474) (.w4 114211287340489510 49614966343926602 131100421517154966 71711064788586))) (.seq (.seq (.w4 120966695289688226 223566098155378426 95497848492329934 92257437471149650) (.w4 12882476514512894 203016655397749739 150806534634800106 147707239084921018)) (.seq (.w4 200062997731675310 244535399801625462 129837125618699406 95494781834039574) (.seq (.w4 106366928817291362 8656169454343697 111820334826855034 222157996430295882) (.w4 48908530071571914 94792898415232410 12033444063284538 203016655238142586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147564332431507666 200063010580402278 222580274399219806 3450982743346794) (.w4 225673019999977602 200202451004493022 125612209349530162 115197179755037882)) (.seq (.w4 152915853090817250 131381269462846606 92257437362883650 63124552914931710) (.w4 174729463775566950 104640588258021642 58477979089832418 120966338753791610))) (.seq (.seq (.w4 125612114707419698 131382450476358402 110552181214353678 115196879174831170) (.w4 14989884730444358 129833247282626562 147847546988466454 148271460279849074)) (.seq (.w4 144048304837300378 115901335449964786 113090034542254262 112103609374642335) (.w4 108021019508934042 115758025233734294 223562739490820286 181484493794771970)))) (.seq (.seq (.seq (.w4 198933653156466730 493923421061122 115200495576486986 144330965222887522) (.w4 200063006321217770 113086108936379254 149679041326812358 131522062765726502)) (.seq (.w4 129837125618698490 202983473479096062 31878907379389074 125612217762780182) (.w4 110693116324284686 114213035341058154 244535885225989686 94368486843681934))) (.seq (.seq (.w4 222580274246782618 144048511048945258 57635422575432727 116180310689258134) (.w4 148130718527328658 153055504091648102 200063006321217770 115056347874007926)) (.seq (.w4 131522062765723806 129837125618698490 180922037860505342 31742545432776702) (.seq (.w4 43846619014697018 44825098441527338 131378881336509546 175851493848186894) (.w4 2181536300073070 203017574422483502 112099275694343874 152352735776148654)))))) (.seq (.seq (.seq (.seq (.w4 200063006321217774 244535399801625462 131101538207861902 130959924631899754) (.w4 127970216092046358 80016686131910310 175574026197470026 110411933358949802)) (.seq (.w4 206956256944917734 150101133530433126 158266948643392282 80857649335963274) (.w4 147848423129552638 131522668464377970 149677770099855630 144051611942588046))) (.seq (.seq (.w4 162061376225447279 50455942269307722 122798597707597474 199922200111815630) (.w4 47223623041751802 198936882966760638 634450458509426 43981828763615234)) (.seq (.w4 116039573165644022 147989976711762018 144330694644927662 200063006321217770) (.w4 153618982324083574 154745599460314254 128989909067436190 115197325877385398)))) (.seq (.seq (.seq (.w4 224268282335104227 147711302038126958 131101538328451958 150698357284999166) (.w4 203019928010034593 198936882966758718 634450458509426 43981828763615234)) (.seq (.w4 49613505886492918 144190227703336138 152915939131985926 131523682076661302) (.w4 131101538207861902 116077841396207614 47218017942706053 257338989242159590))) (.seq (.seq (.w4 60591236102553666 147707415179237002 247352241214786734 115056347859193950) (.w4 31880732741013134 116042055710084594 150663877411147934 19352764203309287)) (.seq (.w4 16114792606663998 12033272152398994 12069212570848366 15558220607196725) (.seq (.w4 192184683359179594 66641629607561230 148131345477731742 222580274309566574) (.w4 203156104354532138 12037558665153954 120968469097942514 140349070))))))))
def a24 : List (Nat × Nat) := [(561,133595527286232924608946234),(250,673463562285932080437032738824),(1063,139104194027593),(859,1139522865776369692),(824,9334971316442705240129),(1593,9334971324141568335937),(85,172882386126022489784818259836956630556683),(1070,260772064323641251531801320413026823166561413757007341760290406570825477781969897337441763339)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200061790810476729 154747712707432542 131522560966201654 144048360654180506) (.w4 224307834711380250 125615052625876617 114212013122849590 144048820233116454)) (.seq (.w4 237500057584242030 94085981137995290 50879297180599866 196120836182313426) (.w4 100137791786653906 154745599492427878 128993370722734362 61857508553070774))) (.seq (.seq (.w4 116044074373158538 11755214961478830 11335834106533866 499511275097746) (.w4 88179322907460986 43982683583612122 33008019818218654 249457415007836822)) (.seq (.w4 147708505997252266 144330694636933230 235528853386760426 115901820869219894) (.w4 154041903428603022 144048820321456286 116044074353888622 184827916562795694)))) (.seq (.seq (.seq (.w4 50596679743378046 61860626646895046 236934974142091358 250449775835287186) (.w4 128990415783270178 115055987072112822 100983144484117366 144470865149496982)) (.seq (.w4 154745569426214910 235528698853527710 114212013184453710 12601001432682138) (.w4 236935197440153226 182755043936374418 130962591736077262 125611290090474306))) (.seq (.seq (.w4 116044074353889290 147848732399439214 114212988096024674 152634455557607678) (.w4 247352241299853562 113089364506775646 149679019851713734 29769862631496486)) (.seq (.w4 114913497140235642 44824939596156034 190912312228774390 82401805875223502) (.seq (.w4 169236939272821250 60730096850637358 96337669132717170 97182012452702910) (.w4 50738851776103898 100982238326362290 148271451688472674 153055504092041370)))))) (.seq (.seq (.seq (.seq (.w4 235528853386760190 222580837042558518 154462904711057678 244535953858564398) (.w4 111538395946881146 18195486264331342 15557791247827226 224409775632094942)) (.seq (.w4 256494216415350090 493687164305946 3588924064727046 147563306133553250) (.w4 115056347878854910 200058406372970654 192845649856633718 96761969070902186))) (.seq (.seq (.w4 101543637807994246 79731096516103010 217373639984614110 148130709842107218) (.w4 149960357383442534 154041903528745510 128988783696482462 153618033121496142)) (.seq (.w4 120650311891622694 250448036422158594 128993370790625378 81175511229598798) (.w4 217373730272515517 50739259772701698 97041463918790046 81137045560822450)))) (.seq (.seq (.seq (.w4 147848113961637546 235528694468776034 244535953858564398 131523119293337722) (.w4 185992232819854434 2189044125076842 235528694520942062 244535885225989686)) (.seq (.w4 2221127426051666 210054388787648149 130255996686374054 79732299110485618) (.w4 2184521500919202 147707930504663198 122623948269752418 163754649843205774))) (.seq (.seq (.w4 210058344266142794 130118441608742558 130252612138896190 148130709871071338) (.w4 152353002059403366 247352241222914290 155025854664478814 148415144115769646)) (.seq (.w4 29769845435371090 130393289461930034 242984611573728486 172622172400451634) (.seq (.w4 50738851765355930 130118441701544150 147566338273904974 152634455557869734) (.w4 147430067643551994 149677830106976526 120829926363828346 111538434703169910))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131523119433322598 130537106524768591 144330870765197786 147430067643551978) (.w4 120827662935462158 111538434703169910 204143740626475814 83813003498295398)) (.seq (.w4 146719933457537499 151645650912477702 130114881127258794 149960297130301914) (.w4 153619617976356866 148412249275567246 130258749766700394 131523119433321570))) (.seq (.seq (.w4 83815404282511426 247352241299853414 255515542690435166 90988338899650782) (.w4 250443951989922646 128849145770871118 144049395756896354 154745599497017526)) (.seq (.w4 148415144115769626 111538473288665718 214702548345589327 56653988130625495) (.w4 229475427643100422 214701672110295754 144049395756896354 154745582380587558)))) (.seq (.seq (.seq (.w4 148415144115769626 110834175961533046 117698277805985358 174872670893970510) (.w4 62564026421939454 60730096890350826 117308293632037866 206253742064470630)) (.seq (.w4 52709155148727706 217373639984614110 149960357382918242 152634455557606574) (.w4 247352241299853562 113087260057604190 154041903465303238 94228277724647582))) (.seq (.seq (.w4 128848552979926610 206292525762678426 78886684462745829 148271464510330250) (.w4 181625410658208990 129411945331890550 204142181553868038 100561554808048442)) (.seq (.w4 214702681572444990 147707397910498382 147430067643554342 94228316379355318) (.seq (.w4 96865981318368850 60593688719984026 121809200351353946 116180310824783370) (.w4 147427022366115038 235528853386760294 155025854664477918 101264026720997678)))))) (.seq (.seq (.seq (.seq (.w4 229336305066904362 44265953854823206 145594153622111398 144329796996111222) (.w4 189223092923959971 123223314005825166 133068560119044190 41872325628333434)) (.seq (.w4 145594153622110714 144330690344980578 147430067643551978 154462904711056606) (.w4 111537335146320182 100560025751850174 244538384805989178 48451928841850450))) (.seq (.seq (.w4 31884052691615746 126175953802432190 115056433772957782 100560025765743714) (.w4 157173158046272314 227083796704070941 147705327657092482 113086108941488370)) (.seq (.w4 100560025762729158 99857815913564986 40039826213504234 152355879696011306) (.seq (.w4 196365259588701374 126034013686268810 40039826192401574 101124680849885974) (.w4 247349638424628010 113090034541072390 114810010026839238 123222407817265881))))) (.seq (.seq (.seq (.w4 83954956354391618 224548391499663686 110411800257694386 235528711648643918) (.w4 149679019851713678 79731191037364854 50737902604585994 128990437227567138)) (.seq (.w4 129415583185834086 189226879989160118 94228462314656934 217370599185256090) (.w4 147707930504662206 133068272449294434 149681781433764674 49754770665344098))) (.seq (.seq (.w4 114774825635480886 149681781433764674 173742982847434447 66784007767133894) (.w4 222580862719954526 114778055378012378 147567764228870266 255934787329301286)) (.seq (.w4 255934697169456374 14149685043367266 16118005204320982 115056347874006582) (.seq (.w4 144330922239529118 148415144119438526 147711542573600338 492788456460522) (.w4 116886300362349598 16150118674533678 0 0))))))))
def a25 : List (Nat × Nat) := [(916,139101912326217),(24,626450253760027923156178296849),(792,139098086514752),(815,139103992701001),(566,1139542656985989193),(856,3691784829590198102385512839299119),(114,12705969703884278833289467311939941683493529479098765957922846)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 162905440321208777 148131882456385250 113087096779378782 59605730186301750) (.seq (.w4 88455828626015974 105345431069461226 179653072578087798 100700982345272234) (.w4 56652313094327258 93667986231331518 153619557803558298 245801508917809318))) (.seq (.w4 100137486920387274 50738641391913178 147708523178825762 149679032726655074) (.seq (.w4 131523119293340454 116601982068231079 190915292887979486 147430067643550630) (.w4 100980756464077966 105066017633930330 106752458067612274 96758752135678818)))) (.seq (.seq (.w4 50457248095472714 149960481939458782 97186736976105626 79730843106873646) (.seq (.w4 217370599185256730 147567764246957246 244535953858957310 104958995708054134) (.w4 3451601085992185 57358169600628726 104923214246778022 179373135269266962))) (.seq (.w4 96759787160143434 100137796242838130 149536014579600182 235528587090791598) (.seq (.w4 113086108936377910 149679019851714854 111537940715080310 102530037053721610) (.w4 147569890164804570 150380993504414310 153618471220089046 149959730318351142))))) (.seq (.seq (.seq (.w4 106789218729270134 46940949655391481 96336539670613106 153055504091646654) (.seq (.w4 247352241299853554 154041903426768990 111538473256292510 147569890164804298) (.w4 150380993504414310 153618905015585982 93700559297780518 110411933521085541))) (.seq (.w4 111538395981614310 250445618368285886 230462557256451175 229332946457528934) (.seq (.w4 154041903443941926 217370599191022690 200058823051120738 43980467276157022) (.w4 151652286635508958 244536074081079302 247350712192274554 115057563354337382)))) (.seq (.seq (.w4 106752900490399902 161218453467139214 101404300377131858 47223004471692354) (.seq (.w4 251011381451621506 211683939779718 43841069841055746 152637449030403218) (.w4 147428624567570682 154744379687770294 131522058488058138 217370599191022690))) (.seq (.seq (.w4 114775826383966306 128990437348413710 152352838943183014 120651862367866058) (.w4 96341062156884266 222583525564549822 108441638682825006 114213159850674890)) (.seq (.w4 90991435700049062 148411184218965410 149679032729931878 128988783692421926) (.w4 170223883215933082 96340134443945074 154041903540800190 97182545085533354)))))) (.seq (.seq (.seq (.seq (.w4 189227228992440038 217370599185256682 147567764246957246 144052281976754470) (.seq (.w4 62174799248034422 200063010626537853 114071670786825078 204848063710170210) (.w4 633441226656838 62139146645079286 149677830101077194 106789227286958330))) (.seq (.w4 112099894217868941 152354007120153562 154463789506826354 94228316295729462) (.seq (.w4 90990190089539226 114778055378011806 147567764228870266 43842159789841190) (.w4 775424240193786 212379901821046 189225150161682534 114778055378012698)))) (.seq (.seq (.w4 154463896880746618 131522058482815134 244535322528124286 247352241185819746) (.seq (.w4 145456865134317662 112839723813114090 110695358435101217 121530418241932422) (.w4 154463789542216962 131522058488058158 50738641352330410 128990437227567138))) (.seq (.w4 152355793787752550 229331907035960487 184438387687627786 90567994750864474) (.seq (.w4 100137796242836158 114213035306191670 154745582392643582 131522058488058138) (.w4 90989752000515242 50458893051037090 148411184156576478 147711456677662290))))) (.seq (.seq (.seq (.w4 152352284797505702 43668383296854198 3449436506231598 60869090530099222) (.seq (.w4 117873154945648302 152634477111871738 147430067643551994 149677830106975898) (.w4 217370599154715746 147707930504662206 152352284889780322 79733463185823926))) (.seq (.w4 44826227057070246 174866456090050582 153055615799329770 200063006321217534) (.seq (.w4 113086585677749110 111539027363171526 217370599185253850 147707930504662206) (.w4 79733463180316770 91026620009091238 114915253806501377 44685486180995886)))) (.seq (.seq (.w4 18085362139989166 123356625642520594 29625295070630354 144330690414710142) (.seq (.w4 200065527467282674 244534923060255606 148412249275567246 111538473288665718) (.w4 152352770128022718 149958227114793934 33991473049148367 79735430151998130))) (.seq (.seq (.w4 97183885184667814 111537962269869474 154041117480651382 147570719185637678) (.w4 235563385001021542 96337759361371217 48451847205489750 31878383334785026)) (.seq (.w4 59043139993834370 117869194844898974 126174248775784482 115057627781075842) (.w4 147989976711762018 131101499583041618 3727 0)))))))
def a26 : List (Nat × Nat) := [(1673,16979746889),(690,6110749953157732616929513171592453810633572448),(1248,42205585329073992948435544057657696303),(931,1557204060140487132770594603015539460401610751288378138657)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 38 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e527c84f8c9f113e1192e31bc6008b9d16f62d645588a8e14c8275c4ac88d9110e1c6031806290ada14782260142027e04e409a0133 else 0x2890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca051409) else (if page < 3 then 0x29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e28da51b0a35946a28d251a0a33946628ca5190a31946128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca251449 else 0x29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a)) else (if page < 6 then (if page < 5 then 0x2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d629aa5350a6994d229a25340a6794ce299a5330a6594ca else 0x2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a) else (if page < 7 then 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a else (if page < 8 then 0x2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a else 0x2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a else 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a) else (if page < 12 then 0x2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a else (if page < 13 then 0x2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca else 0x2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a))) else (if page < 16 then (if page < 15 then 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a else 0x2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a) else (if page < 17 then 0x30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca else (if page < 18 then 0x30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a else 0x31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b else 0x32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb) else (if page < 22 then 0x32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b else 0x33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b)) else (if page < 25 then (if page < 24 then 0x33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b else 0x34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cb) else (if page < 26 then 0x34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c else (if page < 27 then 0x35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c else 0x35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd else 0x36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d) else (if page < 31 then 0x37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d else (if page < 32 then 0x37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d else 0x3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd))) else (if page < 35 then (if page < 34 then 0x3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d else 0x391c7234e461c8b39147224e441c87390c7214e421c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d2719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d) else (if page < 36 then 0x399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f else (if page < 37 then 0x3a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689ccf else 0x3a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d10)))))) else (if page < 57 then (if page < 47 then (if page < 42 then (if page < 40 then (if page < 39 then 0x3b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d50 else 0x3b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d90) else (if page < 41 then 0x3c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd0 else 0x3ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078dcf1b1e353c6878ccf191e313c6078bcf171e2d3c5878a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e10)) else (if page < 44 then (if page < 43 then 0x3d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e51 else 0x3da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e91) else (if page < 45 then 0x3e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed1 else (if page < 46 then 0x3ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e287c4cf891f11 else 0x3f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3eda7db0fb59f6a3ed27da0fb39f663eca7d90fb19f623ec27d80faf9f5e3eba7d70fad9f5a3eb27d60fab9f563eaa7d50fa99f52)))) else (if page < 52 then (if page < 49 then (if page < 48 then 0x3fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f92 else 0x40248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd3) else (if page < 50 then 0x40a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a2013 else (if page < 51 then 0x41248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a2053 else 0x41b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416682c505720ad415882ad05520a941508299052a0a441468289050209f413c827504e209b4134826504c2097412c825504a2093))) else (if page < 54 then (if page < 53 then 0x4230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d9 else 0x42b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d2119) else (if page < 55 then 0x4330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad2159 else (if page < 56 then 0x43b487650ec21d743ac87550ea21d243a287410e7a1cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd2199 else 0x443a887110da21a4432886110ba216442a8851109a21244228841107a20e4418882d10522094410881d103220544088809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1df43bc87750ee21db))))) else (if page < 66 then (if page < 61 then (if page < 59 then (if page < 58 then 0x44c68989130a26044bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c89151222240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a2234444888510fa21e else 0x454e8a99152a2a445468a89150a2a0453e8a7914e229b45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a28545088a0d1412281450089fd13f227d44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a264) else (if page < 60 then 0x45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b08b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b545688acd15922b145608abd15722ad45588aad154a2a8 else 0x465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee)) else (if page < 63 then (if page < 62 then 0x46e48dc51b8236e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234446868d091a0a33f467c8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e else 0x47668ec91d8a3b0475e8eb91d6a3ac47568ea91d4a3a8474e8e991d2a3a447468e891d0a3a0473e8e791cea39c47368e691cca398472e8e591caa39447268e491c8a390471e8e391c6a38c47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37746ec8dd51ba2373) else (if page < 64 then 0x47e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477e8ef91dea3bc47768ee91dca3b8476e8ed91daa3b4 else (if page < 65 then 0x486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f4 else 0x48ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436)))) else (if page < 71 then (if page < 68 then (if page < 67 then 0x496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba476 else 0x49ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a927424e749cc939527224e349c4938527024df49bc937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6) else (if page < 69 then 0x4a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f8 else (if page < 70 then 0x4aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca538 else 0x4b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96192c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca578))) else (if page < 73 then (if page < 72 then 0x4bf497e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca978d2f125e14bc0977d2ef25dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b8 else 0x4c8e9919322a6444c86990931fa63e4c7a98f131da63a4c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989931226234c449885310261d4c36986930ca6174c2a9851309a6114c20983d307260c4c169829304a6084c0e9819302a6044c069809300a6004bfc97f52fe25fb) else (if page < 74 then 0x4faab6f136aabb258b0a5793dba9bd5678b01968729bc5216b1213dca8c259e0a0e5665acd74f1ab3153932c89524cb3754c82b2559a6af7d42ead3651b6a4a9537295651749a6934926894cc0997d32f265d4cb8996d32d26594cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a648 else (if page < 75 then 0x4efcb00148fa7a856c8a2115c9a7d75b7eab4d414a70058e2a4294532c9e57baa54138ca9a358c2a3a94cdaa3d5686acb5591276a5322a42545bac9851dc9d0d395a8b350189fe1411ac8c57e0a63d5d4a8bd585ab0b945face659f0a741624acb55b0eb4dd56827674db8b74d48ea7af5a149e1d5aca8b1 else 0x1535aba852f4b545510271d4f84a3e562a284957a4b2e146527ca56b0a1656d32b5a4fcaac9943a27fc53ecaf314d5271f5b62a1055082868)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9928 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9928)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 30, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4830) : wantedMask i=outRhs i := by
  by_cases he0_38 : i<2432
  · by_cases he0_19 : i<1216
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
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
      · by_cases he28_33 : i<2112
        · by_cases he28_30 : i<1920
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
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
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
      · by_cases he47_52 : i<3328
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
    · by_cases he57_66 : i<4224
      · by_cases he57_61 : i<3904
        · by_cases he57_59 : i<3776
          · by_cases he57_58 : i<3712
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
      · by_cases he66_71 : i<4544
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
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
