import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 51).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3500d203440d0033c0ce03300c8030c0ba02cc0b202c40af02b80ac029c0a5028409a0254094024c0920244090023808b0228089022008701e407101bc06c019c0630188061018005f017805d017005a0120045010c041010003f00f803d00f003b00ac024006c01a00640180058014 else 0x63018b060c17605cc17005bc16e05b016b059015e055c150053c14d052c149050c14004f813a04e013604d413404cc13104c012f04b812d04b012704981250490123046410d042c10a0424108040c10104000f503b80eb03a80e903a00e703980dd03700db03680d903600d703580d5) else (if page < 3 then 0x86c21908602160854211083c20e083420c082c20507ec1f207c41f007bc1ee07b41ec07ac1ea07a41e5078c1e207801dc076c1d907581d5074c1cb07281c907201c707181c507081c107001bf06f81bd06ec1ba06e41b806dc1b206c01a5068c1a1068019506501930648191063818d else (if page < 4 then 0xb582d50b4c2d20b402cb0b002bf0af82ba0ad82b40acc2b10ac02ab0aa82a70a882a10a8029f0a7829d0a5c2950a5028c09c426e09b426c09ac2670998265098425f097425c0968259096025709582530948250093824d0920243090823b08e823808cc23108c022f08a4221087421c else 0xfd03f30fc83ef0fa43e60f8c3dd0f543cf0f303cb0f243c70f103c20f003bd0ee03b50ec83b10eb43ac0eac3aa0e7439c0e683990e5038a0e243880e1c3860de03760dd43690d903630d803410cfc33e0cf43360cd43340ca03270c943240c583150c4c3060c002fe0b842df0b742d7))) else (if page < 7 then (if page < 6 then 0x13304cb13244c813044c012fc4bb12e84b912dc4b612d44b412cc4b212c04af12b84ac128849b125c4961250493124848e1224488120c47c11e04591160454114444f1138446111044210d842f10b442c108041f107841c106c40c102c40a10244080ff03fb0fe83f90fe03f70fd83f5 else 0x15f857d15f057815ac5681598562158055f157855d1548551154054d1528546150454014fc53e14f453c14ec53a14e453814dc5151448510143c50e143450c142c50a1424508141c5061414504140c4fe13f44fc13ec4f213c04ee13b44ec13ac4ea13a44e8139c4e413884d813584d4) else (if page < 8 then 0x194464c192c64a192063d18f063a18d463318c863118c062f18b862a18a06271880614183c60d180460017fc5fe17f45fc17ec5fa17e45f817d05f317c85ea178c5d5174c5d117205c5170c5c216fc5bb16d85b516d05b316c85b116a85a81660594164058e161c584160c582160057f else (if page < 9 then 0x1ca87291ca07201c7c71d1c547141c4c7121c4470c1c2c70a1c247081c046f41b346cc1b206c01afc6be1af46b61ad06b11aac6a81a9869f1a586951a506911a3c6891a186841a0c68119d867419c866e19b466719946641988661197c65e197065b196865919606571954654194c652 else 0x1fa87d81f547d41f487cf1f307cb1f247c71f187c51f107c31ef87bc1eec7ba1ee47b61e587951e507911e4078f1e3878b1e287891e207861e147841e0c7821e047801dfc77e1de47781ddc7761dd07661d7c75d1d547541d4074c1d2c74a1d207471d107431d0073e1cf47381cd0731)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x232c8be22f08bb22b48ac22ac8aa22a088f222c888220c882220487421cc87221c487021bc854214c851213c84a2124848211884520e483420ac82a20a4828209c8262094824208c822208481f206c81a2060816203c808201c80520047ff1ff87fa1fdc7f51fd07f11fbc7ee1fb07eb else 0x27409c8271c9b926b89ad26b09ab26a89a5268099f267899d267099b2668998265c9962654993264898525f497c25ec96f25b096b2568955254c951254094f253494024f493824bc92e24b492c24ac92a247491a23ec8fa23e48f323bc8eb23908e3236c8da23588d523408cf23388cc) else (if page < 13 then 0x29dca7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca662990a632988a612980a5f2978a5c296ca5a2964a58293ca4c2918a432900a3f28e8a3728c4a2f2848a112840a0f2838a0d2830a0a2824a0728189f727c09ee27b49ec27909e0277c9de27689d927609d727549d4 else (if page < 14 then 0x3700dbb36d8db136acda135b4d6c35a0d64358cd5f3578d573548d4d351cd4234e0d1333d4cf033bcce93390cd932acca32ca8b292c94b212c80b1c2c6cb132c38b092c0cafd2bc4acd2b30ac42b0cabb2a3ca8e2a34a8c2a2ca892a1ca862a14a842a0ca8229fca7e29f4a7b29e4a78 else 0x430d0c142f50ba42e50b842cd0b142b90ad42ad0aa42a50a8429d0a642950a141cd07241a906841590494121043410903e40610174048ff53fd0ff03fbcfe93f3cfc93f0cfbe3e8cf9e3e74f963e40f6f3db8f6a3d84f5b3d58f513be0ef33bc8eec3b9ceda3754dd43740dcc372cdc6))) else (if page < 18 then (if page < 16 then 0x466d198465d196464d18f46351894621181460117c45ed17945d517245b916c45ad164458115f45711584559151453914d452513844d513144bd12d44a1124448d11c446d1174459114443d10c442910844190ff43f90fd43d10f243c10e943a10e643910e243450cf43350c843150c4 else (if page < 17 then 0x49d927449c926749992644989258495d253494524f49192444909241490123b48e523848dd2264889221487d21d48652134845210483d20d482120248011fe47f11f247c11ee47b11e347851df47751d5474d1d1473d1c9471d1c5470d1bb46e51b846d91b546bd1ab46a51a5468d19d else 0x4d0933f4ced3384cd93354cc132c4cad32a4c953224c8131f4c7931d4c613164c513124c2d3094c193044bfd2fa4be52f84bdd2f64bbd2e94b9d2e54b8d2d84b592d54b492cb4b212c74b152c24ae52b74ad92b04abd2a74a952a44a892a14a7129a4a552934a352894a1d2854a0d278)) else (if page < 19 then 0x50bd42e50b542c50ad42a50994255089421508141f507941d5071411504140f503940d503140b501d406501540450094014fed3f94fe13f74fd93f54fd13f34ee93b64ec53af4ead3a84e9139c4e513934e3537d4ded3714dc136f4da93644d8d3604d713564d4d3524d393494d21344 else (if page < 20 then 0x527d49e527549b5265497525949552514935249491524148e523148b52294895221484520147e51f547c51e947951e147751d947551d146b51a946851954645189461517d45c516945751594555151452513d44e513144b511d4465115443510944050fd43e50d943550cd43250c5430 else 0x55b15695591562558555e5575558555554e553554c5519544550d54054b15265495521548151a5455514543550c542550354054f953d14ec539d4e353654d8535d4d5534d4d253394cd53314cb53294c8531d4c653154c452fd4b852dd4b652d54ac52ad4aa529d4a652954a452854a0))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x5a3d68b5a1d6855a0968059dd67659cd67259a16645969658595d656593964a5925647590163c58e163558b5629589d6265895621587961b58696195861617585960a58195f757d95f057b95ed57a95d657455cb57255c357095b856c15ac5665594564558e562958555ed57a55d5574 else 0x5de17755dd176b5d717565d557515d4174b5d1d7465d157425cf573c5ce97395ce17365cd57345ccd7325cbd72e5cb172b5c957165c3970d5c2d7085c1d7055c116fe5bf56fc5bdd6f55bd16f35bc96ef5bb56e85b9d6e65b8d6e15b7d6de5b656d65b496d15b3d6c55ad56b15a95696) else (if page < 24 then 0x6185860617585c6165858615d856613584c611184260fd83d609d8266071811603d80e60318025ffd7fd5fdd7ef5fb97ec5fad7e95fa17e25f857de5f6d7d85f597d55f497d05f3d7ce5f357c75f197bf5eed7b85ed17b15ead7a75e8d79e5e5d7945e4d7905e3d78d5e2977d5de9779 else (if page < 25 then 0x66ed9b066b19956629989660d98065f597c65cd964658995b655d956650993964d193064b992b64a99296499923648591d64599136429907640d90063f18fa63d18f163a98e963a18e763698d6633d8ce632d8ca63258ac62a98a16275897625589462498906231887621988461f987c else 0x6bfdafb6bd9af56bb1aeb6ba9ada6b35ac46ae5ab06abdaab6aa9aa96aa1aa76a99aa36a89a9d6a69a946a4da926a45a8e6a11a8169dda726999a5e696da5a6965a58695da566955a4e692da4a6921a476909a3468ada296889a216875a136845a0c682da0867fd9fb67ad9e667559d1))) else (if page < 28 then (if page < 27 then 0x7179c5a7145c267055c0e7025bf36fc9bf16fb5bea6fa1be16f79bda6f61bd56f4dbd16f15bbd6ee5bb36ebdbaa6e85ba06e65b986e35b8a6e25b726dc5b706db9b6d6db1b666d91b626d55b4f6d31b4b6d1db446d09b406ce9b376cb9b2a6ca1b276c85b1a6c65b176c55b0f6c21b00 else 0x76c1daf76b5dac76addaa7699d987659d8b75b5d6c7591d617571d50751dd4174f9d3874d5d3474c5d2d749dd237489d1e745dd157445d0d7429d08741dcfe73e5cf573d1cee7395ce17381cd37339ccd7331cc87309cc172edcba72a1ca07275c967249c847201c7c71ddc7471b9c69) else (if page < 29 then 0x79fde7d79e5e7879d9e7579d1e7379b1e67798de627975e597955e527941e4d791de46790de3d78f1e3a78e5e3878dde3578c1e2d7881e1d7861e177859e157845e097815dff77f5df877dddf677c5dee7799de57791de37789de1777ddde7771dd4774ddd27729dc77715dc476e9db2 else (if page < 30 then 0x7d91f607d71f517d3df4b7ce5f377cd9f357cd1f337cc5f2c7c79f187c59f157c51f127c1df047bedef57bd1ef37bc9ef17ba5ee77b95ee37b81edc7b5ded57b41ece7b35ecc7b21ec37af9ebb7ae5eb87addeb67ad1eb17ab9ead7aadea87a9dea67a91ea37a49e8f7a21e867a0de82 else 0x83120c283060b282820998252082820607a81e607881de07381a20578146048811e03780ce02e80a6028808e020806a012802e0098016004800e0028005ffd7fb1feb7fa1fe47f8dfd97f61fd37f41fcd7f31fc37f09fb77e8df9f7e79f9c7e65f967e4df8a7e0df7d7dddf747dc1f6d)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x893224888ee23688ce1f187921c786d21b286ba1ad86b21a6868e1a2868619e867619c866e199865e18f863618c862e18a861e186860e181860217f85f617a85e2152852a149851a145851214284c212f84ae125843a10d842610183fe0fd83c60e683860dc836a0d983620d5831e0c6 else 0x8e423778d6a3568d423448d0a33b8cda32c8c7a3158c062fd8bb62e28b862de8b722db8b5a2cd8b122c38ade2b58abe2ac8aae2aa8aa62a18a8229c8a622968a522938a4a2908a322878a162848a0e28189f627889ca27089b626c899e2668996260896e258895e2568956254894a251) else (if page < 34 then 0x967e59e967659b9666597965a591962a5779482517940e4ff93f24f193a64e8938a4d593524d3933a4c8931a4c5930a4c092ee4a6927649b926a48f922e48891f647c91a24679196464918645a915e453910e43890ce43290c242e909642290063ff8ff63fc8f863cf8f2a3ad8e8e39f else (if page < 35 then 0x9c1a6fd9bb26e29b866e09b6a6d49b426b59ac66b09aa26a79a3a68699ce67299c2669995a655994a6519936648991663e98f263b98ba62d98aa629989a6249886620987a61c986e619985e615984a60f983a60c982e607980a60197fe5fe97f65fc97ee5f897de5f4978e5db97365c4 else 0xa05e80e9f5a7d59f427c79f167c49ef67b89e967a09e5e7939e3a78d9e3278b9e2a7899e227879dfe77d9df277b9dde7759dd27739dc676f9dba76d9da67619d8275c9d6e75a9d667589d5e7569d527539d4a74d9d267489d067329cc272f9cba72c9cae72a9c9e71f9c7671b9c4270e))) else (if page < 39 then (if page < 37 then 0xa7369cca72e9c9a7229c7a71a9c5a7029bea6f29baa6e29b7a6da9b5a6b69aba6a2976a4a68fca36e8cba2c28aba25e895a252893a24a890a23a889a216877a1ca870a1be86ea1b686ca1aa869a19e866a196863a17e85ea162855a152853a14a849a0e2836a0d2833a0ca830a0ba81a else (if page < 38 then 0xab1aac3aaeaab9aac6ab0aabeaaeaab6aa6aa96aa3aa8aa9baa56a91aa42a8eaa36a8caa2ea8aaa26a88aa1ea86aa06a7ea9f6a7aa9caa70a9b6a6ca9aaa69a96ea54a912a40a8eea39a8d6a34a8cea31a8c2a2aa8a6a27a89aa23a886a20a87aa02a7fa9f4a7ce9f2a7be9e5a77a9da else 0xadeab79add6b74adbeb6dad92b5cad56b54ad4ab4bad1ab44ad02b3caceeb39accab2eaca6b26ac96b21ac82b1dac6eb18ac5eb16ac2eb0aac1eb06ac16b04ac0eafeabeaaf8abceaf2abc6aefabb6aecabaaae9ab92ae3ab8aadfab76adbab6aad8ab52ad1ab42acdab2eac9ab22ac7)) else (if page < 40 then 0xb2f6cb2b2a2ca7b27ec9ab25ec93b24ac7eb1bac6db1b2c66b18ac60b166c58b15ec56b14ac4bb0fac3cb0c2c2fb0b2c2bb0aac23b06ec17b056c12b022c07b01ac03b00ac01afc2bdaaf62bd6af56bd4af42bceaf02bbdaec2baeae86b9bae6ab93ae46b90ae36b8bae0eb82adf6b7c else (if page < 41 then 0xbba2edebb46ecfbb3aeccbb2eec7baeeeb9badeeb1babeea6ba92e88ba06e7ab99ee65b98ee50b93ee4eb92ee47b90ae40b8fee3cb8eee2fb8bae25b876e17b852e08b816e02b802df0b7b6ddcb75ad9bb5f6d7cb5bad6bb4c6d21b41ed02b406cffb36acd0b33ecceb332ccab326cc6 else 0xc0b2fc7bf1afc5bf0afbfbefafbcbed2fb2bebefa7be96fa4be8efa1be82f9dbe72f9bbe66f98be5ef95be4af90be3af8dbe2ef87bdfef73bdb2f6bbd8af60bd4ef4ebd2ef49bd22f47bd16f3cbce2f30bc9af25bc6ef18bc5ef0ebc36f0cbc2ef02bc06ef7bbd6eec))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2684 then i else 0)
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
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 60, refAt (2624+i.val)<12333 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2684) : refAt i<12333 := by
  by_cases he0_21 : i<1344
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
  · by_cases he21_31 : i<1984
    · by_cases he21_26 : i<1664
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
          · by_cases he29_30 : i<1920
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
    · by_cases he31_36 : i<2304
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
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7279, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2684) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7279, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 102247604264446445 60027534579271346 181486405326276262 15833218701530154) (.w4 49470350310965714 247768913146480066 345299429832336062 247463215860351686)) (.seq (.w4 36662955589305226 33988543887384802 35255503298432182 125197482898523079) (.w4 112531083183558119 119560093516372718 74249532924305662 347978798092848614))) (.seq (.seq (.w4 9929838008018514 376551214088391950 179375368641252054 59187675434652654) (.w4 59604149626537614 306879920923282150 71878594204594 178108404894869078)) (.seq (.w4 167979707958887110 243516518872450026 346991329283873422 119981777927605362) (.w4 33993581782306186 167693843525600234 111255791536771746 102247604264438894)))) (.seq (.seq (.seq (.w4 60027534579271346 6409098544481958 36803512497668434 70534391860470) (.w4 377399096626325078 232580199633201630 306879895152691842 178108404894864306)) (.seq (.w4 112003034360785350 195417874844945937 376551214005298770 59604149626538710) (.w4 239048162497077778 376589512285033114 118432827901152593 350377107777857234))) (.seq (.seq (.w4 120268247694380146 376554645688356234 111260546126122094 312930464691062434) (.w4 377679587703849114 376976871276095978 59183002435529174 239048038063605390)) (.seq (.w4 375428732948779674 252835543253493930 260583914456024406 349806615863692406) (.seq (.w4 74244902933702342 312794189969559006 18508102872793554 100557976982723458) (.w4 206958194011606702 5427943207537774 377539838379491330 376836129492511206)))))) (.seq (.seq (.seq (.seq (.w4 59041182486960594 167555275054195218 366280770620429254 117589635687026351) (.w4 63263749753087334 97605483414099378 377672466840751494 377528877592806086)) (.seq (.w4 376968925586336230 70534146501078 376268970336527958 65094182963972738) (.w4 59604128112903826 178108404902994450 177445966446007218 178669851725734493))) (.seq (.seq (.w4 375846001862452746 59604149630866238 178140312040442714 20770219209723485) (.w4 226950360552902254 130674777349228154 118438102176829094 21606793019067526)) (.seq (.w4 344043435692196178 118291342873929226 168256806595798898 131528629803881098) (.w4 102251220806864526 60167099541686494 177411061182957214 97745830051517246)))) (.seq (.seq (.seq (.w4 366269758014294258 296891888816133063 12042051325857466 70375199147122) (.w4 114493445051712218 35969647827059102 178674073454448278 132617731389852994)) (.seq (.w4 25685367105459358 78752479624236270 117732206908607694 76640210650473582) (.w4 105064153862047878 109708134277122422 112666877128805466 361908274574461566))) (.seq (.seq (.w4 101685959994969290 237499835320961874 181909386623780542 69174766980500162) (.w4 287880506025248482 328702035574200266 103803950364174246 118715642854451630)) (.seq (.w4 114634328710388470 114492405736869026 62137518825342162 357547576276920490) (.seq (.w4 12174568213384394 40321305446515426 118717485583631486 363279435387440290) (.w4 363349455197113614 119559939114733221 86346415595522654 357553259476092562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130677126696347586 116461317469965918 25966077613901426 48635889961337978) (.w4 131523231128030498 62145653715439246 43417959852607226 117028510984907182)) (.seq (.w4 64639127957081410 74381659123163914 103797653896766166 319407752376297914) (.w4 113793670410342034 313820592387721946 25412808260000669 21603984043999242))) (.seq (.seq (.w4 355299634110858538 178675688404357810 130819010967180242 103805367718455162) (.w4 117028510984907182 80575195044187438 366278678676965042 269161470949762195)) (.seq (.w4 118435907287587018 217516177218020914 106047843161547742 59041182494426818) (.w4 64529974565604186 59745050335184954 97744644817356446 366274727367214830)))) (.seq (.seq (.seq (.w4 317577752724931299 115194409673100582 21603984043999970 168396393025175554) (.w4 124773230557467310 329403811821457050 375426615420061362 118715642854446002)) (.seq (.w4 366271772404550818 365717691582939875 119419549294200458 116607251058754770) (.w4 58909799589416550 74107120341291830 25543856337658670 94505998746585462))) (.seq (.seq (.w4 48628317994550946 342491925764967262 95352605764818558 60312552908195530) (.w4 357132228242645770 119419381783401278 43419974117428386 178387934086629114)) (.seq (.w4 62041225801831378 100138513580103605 104077750204835794 309553997734283946) (.seq (.w4 117028510980969430 97745684024855854 366272481040992498 356142100829734627) (.w4 124345009176516990 97745808576679558 329293705976285426 45820066285559425)))))) (.seq (.seq (.seq (.seq (.w4 58345350452815530 124632716162434698 242846159077707154 96899085836815682) (.w4 64672378713212606 61157686784756898 62138060308809394 97744103474668298)) (.seq (.w4 59746411837459054 101684641470024530 342628540077771126 173321384754091978) (.w4 42861121727669359 296886962194023694 83952439731980207 256357292959926378))) (.seq (.seq (.w4 31736512211390034 206391769447206118 375417501475871662 206432124965819014) (.w4 365709922062241381 206391528874253474 172901285161665670 74107120333688458)) (.seq (.w4 109707473081273118 59745947951762522 101967434947438638 60731728992343678) (.seq (.w4 96908217132197382 64670742128298646 315605658229874678 173188378231907454) (.w4 119419381783401278 43419974117428386 62137519017108182 329260802339441542))))) (.seq (.seq (.seq (.w4 95396010542044082 46232851187833773 118298150694232446 178668133688478358) (.w4 25969689756116110 114636098363921350 350086583513687183 341680726928598538)) (.seq (.w4 104077750211644269 355865165449726850 109566580767663922 60307819888839538) (.w4 64952345948653210 131100777960511870 25967984362333326 119423169996985286))) (.seq (.seq (.w4 177409179792510138 179800729405395911 13592328140947462 296469873894293506) (.w4 77766535555515390 130959881741864562 118293035270602850 371768926847313966)) (.seq (.w4 173329673831524794 177407015148522750 80575195044973890 60167116820251858) (.seq (.w4 59746300124399838 8940290392524446 288274635057070494 129419560309162870) (.w4 211921939196216018 0 0 0))))))))
def a0 : List (Nat × Nat) := [(241,1961818805635403728194403397520440538549436500744939331588),(889,306288694355698952873703845029880785371164),(1260,13423181897),(2581,314469112323239502453334581253),(2229,328066433491065338022581706035710285840415),(2340,23112682160518061201344855567686304616585420455946),(2251,21997306319579477194371614860388425120653892742569794690342940),(491,12698222890805085595623786486131666370599200194585),(1265,22016165668116948984538319749364356547264878206986),(2112,189339092258963957361417056810485801469100951819493387),(1505,158853881379768976951104725380681816973483541716011177936612257174779564435698141966000540535295756071096421349163012)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292101453846878085 115334391034616182 226948062886956710 342629003957570694) (.w4 118717361000359610 79870983601458338 60309134109509282 114493406659020462)) (.seq (.w4 271134759277625410 117034678547582618 226985562162663054 50173118638792445) (.w4 131945361850172414 230605429265343966 104081259094018210 271134759405030274))) (.seq (.seq (.w4 297311945035153506 117034678401040798 97745684139805998 166286756590323954) (.w4 106048134924666514 113373412101916322 129663485680620486 226977942758954938)) (.seq (.w4 214840966609831509 45255681959336498 296472356115776702 176558926514559282) (.w4 289430641381153222 104081258894657262 130819286071971106 103805367718455162)))) (.seq (.seq (.seq (.w4 242846159071023934 80575195044973890 60311088556344530 96618723210495662) (.w4 306879912333085638 243094216213073046 119417242816415210 127720222286192047)) (.seq (.w4 123221518970720950 12888640670864374 45389427038946334 261842103527604610) (.w4 90427802919574818 112804711442222758 355583720537132358 117028511140095674))) (.seq (.seq (.w4 80575195044973890 60309134208861394 3451528346666670 9792712283459226) (.w4 366274727372719094 337840342986556135 14849048524169450 119560523004452746)) (.seq (.w4 192889427462003430 118299314429692814 130675846736450434 124766044785420726) (.seq (.w4 297313332309200538 70300482213709650 59041199633794874 178106751395628702) (.w4 113789242265117398 242846159123452730 178149653644907442 121110061528326749)))))) (.seq (.seq (.seq (.seq (.w4 312518091143745158 352214452906154 296889423247514446 271984643365611582) (.w4 14571744200692694 227502152104317851 170926257330264338 26143017115126966)) (.seq (.w4 225813302522617013 35677230430098098 316317951723144126 132653275534525934) (.w4 35677981967063314 176558879377391874 375420744157307682 114634255692010418))) (.seq (.seq (.w4 312518568737835750 375950404984309998 348257172204357942 172898931679109514) (.w4 89863942242112314 302095533721821983 77628199056771126 376018127058700174)) (.seq (.w4 293650159144209789 302094249526624266 296889234300279922 348258503673841554) (.w4 316317106587249086 100137465513711694 166855354245121770 119421043993158238)))) (.seq (.seq (.seq (.w4 70441133800621266 111397074342840790 80434913051346602 324331339480998687) (.w4 122942839948255386 345583159943171354 117595785868674038 375990828159144798)) (.seq (.w4 173323502021579398 218919063770959102 119138078589651450 113936215206242474) (.w4 376018126913350078 122934198233530593 73957960458375890 117595785993069738))) (.seq (.seq (.w4 177833290866429558 227931043522088634 62279394550153642 176564832196562294) (.w4 109849009418999930 66219137984825970 242847821449332394 80432799699242306)) (.seq (.w4 177408677295229830 178677337803363227 272821384265900831 290137223807833718) (.seq (.w4 121256579826384966 177411060910727966 25410084501685458 48213952393448650) (.w4 77324463833814 362480244015697262 178675688404357810 368102068442311086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59746459140298734 351073244843411102 112662814165901898 176558789226995970) (.w4 290176694377976774 75790889442807401 14989631455561782 130262714020206990)) (.seq (.w4 368107754984246646 111255091427090342 173745735872219358 347834525853879558) (.w4 308850237436536570 117028506810524386 112663527041731770 118295221394546946))) (.seq (.seq (.w4 366274748890286990 53411640209352927 179096646929419534 33713519859671770) (.w4 121249321218802678 114490391559480562 114634255695948206 17637527050585298)) (.seq (.w4 365994231553655610 180497562082936214 114634328799641970 168397500962116558) (.w4 115199086998127606 218920455442832983 94227152413985362 60026379272784842)))) (.seq (.seq (.seq (.w4 172480816464070614 59182435357368998 115201973004739822 120970839875584722) (.w4 100137465611494210 17804724695795434 21885467610777202 70383888171398)) (.seq (.w4 46659616655736842 271703168093848866 177411061063556482 43421138071524158) (.w4 175714192429615342 96060063965711650 92932087846602918 94507029552243946))) (.seq (.seq (.w4 214556957534260158 89864062548117742 232438426910500075 59463729971006546) (.w4 73960202359605866 89863942345528122 105908350953884643 288726537395833518)) (.seq (.w4 71749675847078 332496325646296258 100135180500141046 121255510570501866) (.seq (.w4 96063491562737102 103797335947815134 114638095342046462 178112364706989266) (.w4 362478847130440626 176562899467963778 176595798903952306 3035010735742541)))))) (.seq (.seq (.seq (.seq (.w4 315051494785647606 100137465370319182 109849009407331794 359664188522825682) (.w4 103797335905602882 321629501181988514 130402437982921646 341361232867954090)) (.seq (.w4 319407752225695178 117028609726156154 178106789929753334 70534392877979) (.w4 117597495516400854 114635973678934446 110241793554058390 307021556268861742))) (.seq (.seq (.w4 141938071432007566 144752907100950490 147286259203379242 307586335751606378) (.w4 139265154369261738 138138459892289722 137012602933940446 283661100159013122)) (.seq (.w4 135464529215295782 77761574909186882 137575149313010002 284362369528303338) (.seq (.w4 114490219806922754 242846107583844558 62561208827972794 59745350941215606) (.w4 59041182468998814 133352852708074002 132931632420032190 121104675440890490))))) (.seq (.seq (.seq (.w4 113374546267411378 300692856323156138 71298648180182 365856148375011346) (.w4 130959881597947494 372469367245577350 114641415587825826 59604149635713246)) (.seq (.w4 3451236108673554 118293554795971682 365893463097412494 216605939538321) (.w4 9788142433411098 225707852282137786 212173770664017 115900850268733598))) (.seq (.seq (.w4 225676533602527390 155730761899773386 158545593289478490 160938212198388142) (.w4 343052603736920566 171353022563029306 158686438275748622 356845264101772174)) (.seq (.w4 39477323177076274 173188936359280702 166286756524264702 178528671557558802) (.seq (.w4 113373635387920122 366272811861480346 127162868528228255 45254316124872718) (.w4 343086503803027610 268605568969807221 41454958010637586 56551754929603698))))))))
def a1 : List (Nat × Nat) := [(1612,321786216997244819620631341856445983472394957960364063),(1899,21270224066005708448265289290811260939),(1265,2687520223158807249089150360029828680086044703),(2112,34231677848794815162359856936824070154),(2220,77380144839935371446190218),(185,30907127032961098461398295968445866001),(1604,172881056248997027308353618431607713177605),(2671,1509938862305823845982605377982813661178915329818038433989876735541276),(2247,3911146636223069790218),(760,23386847579161385184904839168468654597976386699292),(1254,2687520223158807249089149695933498241103159306),(2131,1342620260026931245962785644176960811814586136848542867467),(1603,21103401177682567486884501308856958987),(2535,1551065843785432738707553199796620205937490219153339301919),(2437,116710408851942227630138019696660372927408749943223374356794375872751524233228),(401,2275292307391811747501120813593566952035644995642910484359239565240904929361233778690088005935395250154602507)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 289993286437111365 375417321068371482 59746300219560882 43420975039579806) (.w4 366269418837709774 121528202295674439 256221645099302914 230177251326102718)) (.seq (.w4 70302032710801742 355857906885266522 79873814000640738 118291695117339482) (.w4 173886469109386126 59746300175258986 112669896689125022 156335342917979286))) (.seq (.seq (.w4 176423489110611649 124070565180276738 156289047404550414 104078952655816262) (.w4 312513479411174690 80434913047816498 177411060900374430 118715642854445882)) (.seq (.w4 79872023058391778 59746300128988250 60167116760614558 43422903299678738) (.w4 201863633978067846 304628078270940654 14144132612817970 35680537460277642)))) (.seq (.seq (.seq (.w4 181906813636772118 15000021100990070 112671219255279690 356843894009956590) (.w4 117028510984907182 114636119839150714 102247604264437982 59464490136569522)) (.seq (.w4 176558639023720086 130650464870270162 2182635821799694 131100984163248002) (.w4 177411060937598878 114636119839150910 102247604264437982 113373412102440626))) (.seq (.seq (.w4 230150567762400154 285069089211746358 371063925203346354 80434912831016570) (.w4 319407752376296934 106055286112456058 59604149597570986 176560253751206418)) (.seq (.w4 173323502216483782 177407015148522750 123608135844039866 118291682470860990) (.seq (.w4 334331269089134238 366272296404454654 342627230119531419 328698878930127766) (.w4 104395014939022142 175853332197349709 100143555863710402 118292790572420538)))))) (.seq (.seq (.seq (.seq (.w4 117033424426699670 97746113507036290 367680426188048638 128006374531468870) (.w4 81708675687451890 89159872652446142 176141241050535918 123646561612010374)) (.seq (.w4 222860314835228598 111255091286051782 59744869896757842 59604128113304166) (.w4 113364152382727866 97744657580888694 114634328655735214 334323224456662146))) (.seq (.seq (.w4 128707600758934782 208054627471791026 213572697070051354 43280276030692346) (.w4 309552197993301090 59745350975687278 362473449551627934 193275447437759446)) (.seq (.w4 38211493193385530 5426757995266050 8944520757191390 100143572860080810) (.w4 204706286842483530 111259566665311794 59609213354184250 132654529841266750)))) (.seq (.seq (.seq (.w4 39477323235262550 178667562457435490 128426885976757202 375422685588432158) (.w4 366274727477185790 71148304372679 369373821140279494 61154229193999294)) (.seq (.w4 323910832063449122 287880506024470022 328702035849189322 173323502032071086) (.w4 97745658254396670 62137518908442866 168397539616822222 9647228052940970))) (.seq (.seq (.w4 100134725227971518 271704667037175058 104078304255614098 168401838876462370) (.w4 333627663048053378 126035864859513814 173182893577145990 103796880625832766)) (.seq (.w4 361739964755805926 361910293477264658 111400111091951274 61153309975972914) (.seq (.w4 114773665943457202 60307845882913782 214279820643342718 328702035849193454) (.w4 118715642854445882 103796356621864098 366272751623931642 323917115838994379))))))) (.seq (.seq (.seq (.seq (.seq (.w4 175713930429404522 173182932170512330 97745808576680766 366272751623932146) (.w4 197387503840565195 214276676527659458 62841185066617986 118715642789700754)) (.seq (.w4 97745658309057270 80155648773687538 318561300206257842 63123531961145714) (.w4 126456634171787306 366271772474938170 358390782519846663 62139606463357590))) (.seq (.seq (.w4 351499288440281034 41455794520691634 180355093744787498 271139586768306606) (.w4 166427154590662722 64642538103575502 289852647634569238 230883597117230706)) (.seq (.w4 244393824945902954 79871761230661378 319407722111895354 375850807864657586) (.w4 113373412101916334 80582938860922002 177411061003127514 119419381783401278)))) (.seq (.seq (.seq (.w4 124176377197171654 71150396224897458 372185938077355166 255799784694548386) (.w4 118717485423335062 99292735494095970 59604149605043142 60167116760622602)) (.seq (.w4 262548827672617490 71189162708503822 58900393481807533 239325630167324666) (.w4 367124864603327906 127297524235701486 115618297238068142 352361318516710))) (.seq (.seq (.w4 48626037067415566 117589214749727886 173182893577152050 103797542052369214) (.w4 17804613145662414 168403247462155574 59604149597573806 281371596115223058)) (.seq (.w4 91279249148576178 130119713215549030 58910108702546238 25266264157523594) (.seq (.w4 352438627933086 257346342511248682 175714364228572798 106048598924789734) (.w4 21604585339423186 72192013960858 355293608327710358 118715643042669074)))))) (.seq (.seq (.seq (.seq (.w4 126033588471798518 43282226001417158 130826222219887714 366274452529812402) (.w4 101829777224402919 362611944836631486 68471156844210114 63405861470414090)) (.seq (.w4 60027130056124586 185142796673423258 129698406753439138 119425369199806038) (.w4 250867830846163347 129692612835082986 116603794444590482 58905762414923402))) (.seq (.seq (.w4 351919675317751110 242847821276849142 173329115429408254 178530643073244354) (.w4 86248073798815366 26251190385053265 91276389477191270 109707052188634354)) (.seq (.w4 182753210042615814 343761758575986338 117730398750451290 12175100747389798) (.seq (.w4 127298610902402318 18929963131011082 265791936093684858 259038619491049718) (.w4 173188936580009586 43282226001415490 168397539605808226 178107137723139850))))) (.seq (.seq (.seq (.w4 15279000578755766 178675688575012210 130928581006659206 58903954001960654) (.w4 253830241523928390 42154814221133402 295620140146298126 15277548819392582)) (.seq (.w4 178107137753557422 351495573023556814 130820948175554534 106329381369254834) (.w4 122799108821027042 114771892173475058 242843900102510166 128957328408907074))) (.seq (.seq (.w4 238342336021078170 130959791350947218 119558294019057646 58061483378808838) (.w4 33004330451141826 40322774342631434 117596056664612226 117028510980975022)) (.seq (.w4 63403443282709382 124203889460184962 168397848929440690 178675688404358098) (.seq (.w4 170222981121943722 238243272760033846 4435354852989869 18936856774773950) (.w4 4187067228037366 0 0 0))))))))
def a2 : List (Nat × Nat) := [(741,348491351847953545218029893784317870612619),(1254,190087381097277379655902431769462314903856896196993034),(1265,40047172057014811659573151674864615455),(2196,1551065843785432738707553199796625646657080798948366729226),(2340,23204026012851242633732585869731009221932576129034),(2497,328066433491065338023577924808328696299566),(2670,7139962816313299977154640079986705),(505,1551065843785432738707553199796623530594296230911370706949),(2544,328071085809345381789517526911358625472522),(1753,12706331413242443867883188086272803791101132867881384601165834),(304,3840253029512666612961676404789253099290961134182766670977488450130582988725877350410),(29,3284472780418460628438020953899569756270877114003814601071621607063109650492685601965142032682093886485801096479760022086259317173232128285479108613)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 32863429788631157 211121432892426 45248869939488954 130956235405852826) (.w4 375420898867223910 39478186297330990 124202897360620914 177403575010397694)) (.seq (.w4 168257115651642318 27795664713973879 18936212332282794 342488232118258994) (.w4 228775773317958730 116603794509463670 72272048526140958 70020128227920094))) (.seq (.seq (.w4 345450655680890530 173323502216479938 351495573083458882 67626298193023622) (.w4 333622187084811038 126037952163022570 168397848754459590 178675688404358098)) (.seq (.w4 42900927393894022 96197627483202913 117589098816020690 129658039378971902) (.w4 359376734980735094 70019840451482422 104923424990496402 121107776377137582)))) (.seq (.seq (.seq (.w4 100136786755659526 246786976197715210 309554276909387262 115621260612015062) (.w4 50180217214567618 58061797050881186 352361281422654 40463258455572494)) (.seq (.w4 259032800055467394 168257115651642318 47083993678124195 70375202161150) (.w4 342914499097464118 228917129152629998 106893504794797598 345450655680890530))) (.seq (.seq (.w4 127300260288597262 259028655243200746 62279394777173618 173188936476331466) (.w4 119419381783401278 178390201888869254 168397539490862034 130820948175554534)) (.seq (.w4 94514789626385330 77904206401309566 42161917085460650 246646444072993202) (.seq (.w4 72694144812783570 308291758277332158 124202734059595610 127303064850343978) (.w4 317581733936169678 21886154767401210 46795225616155178 346433181187376426)))))) (.seq (.seq (.seq (.seq (.w4 104078304026502134 63409769892875554 178675688404486118 121108455039112146) (.w4 173182893577145990 178106914427573054 71189162484770566 107034362708954517)) (.seq (.w4 123362956435459590 125890454617394666 177411061009031078 70301813629717382) (.w4 59604149630863274 71749616476690 366274448234981234 120975143494655911))) (.seq (.seq (.w4 114778536472944182 90712456211799962 317574737558445990 46514399223808010) (.w4 257349340342059010 178675688404357810 117028635723371474 118300585809349934)) (.seq (.w4 93944083861277582 182893943200090026 351778637423512842 306879912333085786) (.w4 308859132153629958 80434913007440770 248586289678714854 273804953285754886)))) (.seq (.seq (.seq (.w4 273845038333105654 212328397087173 5418563109453826 309557571171851402) (.w4 113645541217869414 2463934908014094 309978112971312318 126175133387266558)) (.seq (.w4 351776932264873334 351075241887730954 93945668713121798 59744878718166630) (.w4 59604136810843426 177411061182964402 351497312557536058 366271484655634670))) (.seq (.seq (.w4 100146197197268731 114781079094363882 80434642294741254 88596398612483202) (.w4 126283590994430578 50324632287914318 75507533033046762 56789318277729102)) (.seq (.w4 90425650980003218 233416356499492082 173323630886328678 359656483396717890) (.seq (.w4 266392058811845762 182617519234557577 117735037556696054 125328513655707214) (.w4 18929963131011082 270712027205665914 294361517376217286 114490413125010366))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103797542103099822 173329115544356046 111397074356341738 80434913051346602) (.w4 177403446161378646 168257115651642318 77057598656325802 82967633479534746)) (.seq (.w4 283236731592581330 183036085182335030 323916944015435538 348260268774460686) (.w4 100137465513711694 225397218781759210 173323502216482134 178106935958641398))) (.seq (.seq (.w4 66222080051586822 60027938352465874 366271768123484142 207517428738463311) (.w4 283274823589633570 45535030940208765 40322061360762398 177411061173657810)) (.seq (.w4 41414543237252302 11760348464481898 180357627555021998 120967614342175650) (.w4 43282191825182578 48629937015558786 228912344686037307 153901745751271050)))) (.seq (.seq (.seq (.w4 152493739553001762 155589904168456410 156998073622139062 158263856320155810) (.w4 159671188255477878 161078528780341334 162345131817242678 163611726263947278)) (.seq (.w4 164456108245454822 164737540439609278 165164833684656026 139264385610747782) (.w4 138843036417068998 39484461374571034 83109144154017626 136589913727504210))) (.seq (.seq (.w4 134760274837708666 223706311641992934 285206378017263386 73396406299070186) (.w4 172901276677246142 48635430271126706 327291770216188766 323912249504896074)) (.seq (.w4 233423671048611334 90712455982163906 108582324591859278 66219198119480298) (.seq (.w4 375428149002307242 178106935958638798 112662814098925318 178395480491624422) (.w4 132930622978462674 168256402685629058 309557244715406138 133254394914214870)))))) (.seq (.seq (.seq (.seq (.w4 107034594382651405 58910108701755114 25266204137557510 242853993094251618) (.w4 43280215887254450 172932475170231887 288726726368234965 172899661723009742)) (.seq (.w4 187817680824372402 350791769742837458 59463420813313754 79730228941491222) (.w4 63411801322359422 317581734015601170 12174387616089438 182608310628058382))) (.seq (.seq (.w4 346433438885422750 104078304026502134 168396470167342370 43286224605090438) (.w4 173182893577147350 178106914427573054 71146238559856390 131347327609022202)) (.seq (.w4 6966761421085538 25262381307465254 200345653692924246 177403398677794094) (.w4 25266267357161902 5563093199169846 70375219593330 18934958449826422)))) (.seq (.seq (.seq (.w4 126173093352506858 124342599719518278 297844638244869042 129832130489549690) (.w4 127444248964697750 293794740518847182 132650548393223686 33285895661229374)) (.seq (.w4 33714889831285366 124345322689855558 73397037677744942 59753051971325118) (.w4 84937945509209842 182891950362920970 60028513938248774 359665580358182410))) (.seq (.seq (.w4 173323502216488870 63409361820257534 80436888518855186 129797574559599746) (.w4 52573253737982262 270709802245096754 58898714070027686 131382240090196006)) (.seq (.w4 214560032837274890 72415946953791102 95493639344294250 59463412099648134) (.seq (.w4 79730224621750910 335309477922541174 104078304026502394 63409361781329186) (.w4 133211732960152082 351107303753197306 0 0))))))))
def a3 : List (Nat × Nat) := [(1320,15347317266647832013994111566825797216527353978885),(1398,344405304644094885610066105313839713181742),(2570,539771176937214692836744765445),(505,189339092258963957361761865209548364982603785510961162),(1945,14251246749674446846411886301105971933965048725509),(1601,6155350080597313117174445501428639539880091712),(2012,296744004347103692749136576976551380418572),(590,933803048744111767381520329350771960208404022079504517393162566184833560206327813),(1228,5760590594049140016254093256458252),(2494,3840253029964786216019283273305731329729580204127876731548492735300760208110025687050)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 375420418053179365 178106914479870898 124739314265696006 308011589264015794) (.w4 48630452446497950 59751076142713010 344034609312769014 118717360841237010)) (.seq (.w4 39479320175249938 204326826537455258 129973658420186541 366139839563767822) (.w4 233418774578137310 173182803334866706 178387221148667202 357125390388892626))) (.seq (.seq (.w4 327257441862751038 343761758576510982 12179906735184802 353396405896462) (.w4 270714067184582674 369366567107371254 173188936353120690 63407325929605650)) (.seq (.w4 178530643073244354 180536147986419354 79870730196034781 343762600390100650) (.w4 129947172283421498 285910795655387286 131943210012444274 112803530090151946)))) (.seq (.seq (.seq (.w4 233418774504344902 323910377056837878 72983672901274894 180499636362217346) (.w4 63413167170067650 173323502199445166 80435333707664706 131520503736767438)) (.seq (.w4 309557244722615218 204326826481228822 360084769188154989 375843270490132098) (.w4 108163213112313482 350649288390936242 90708955635327506 43282221615222282))) (.seq (.seq (.w4 175720639402804322 58055603529913146 118297703763738634 369130425358816210) (.w4 102951652491601625 60027697834428426 252562985672837758 369085998184073382)) (.seq (.w4 317581733852024366 352438594241886 182612468326401322 323917901751458954) (.seq (.w4 175714364228176782 178530638768969390 309554873818878926 126456634171788674) (.w4 173188936573459478 242846159071023934 351497312559764402 106337876911696042)))))) (.seq (.seq (.seq (.seq (.w4 173187016731076006 253020326685378798 59464455926784617 338968059677705890) (.w4 346428821712737358 252980997884290038 90714758140200998 178676628920405122)) (.seq (.w4 121395831257506454 173188936573456018 178108705546113854 376096468468311814) (.w4 236766028527372526 348399017612347694 292242165624933922 68761621354848778))) (.seq (.seq (.w4 308006379382967530 312515399107415246 242846107583719854 78323807523768542) (.w4 77196369991763618 102256241443014290 173327582141810354 99715678150921486)) (.seq (.w4 21613703675317902 348362992759670022 173188837545548214 59604149597573950) (.w4 21289275980325394 69598624437699022 219484109719152986 306602466091402890)))) (.seq (.seq (.seq (.w4 67908567704338966 114771887872085450 80300179907087906 21604585371536598) (.w4 2754678207086746 103796940683149374 117034678514814322 166427154649258742)) (.seq (.w4 59746300168308686 340384114744428190 60167116760622602 351073124459946514) (.w4 43282221706192646 288730169761835178 124763785588704518 2748407903495542))) (.seq (.seq (.w4 112810496489488446 90714848458116482 43279301037463510 79872147611789742) (.w4 59604149605043142 183180340251535126 60309134373103050 113369336408245934)) (.seq (.w4 366274749053216506 130822047521343791 342636159432329518 59746300226114482) (.seq (.w4 60167116760614558 366280027346248210 70864050743052591 30895626352791122) (.w4 634923136385914 119560492945710654 230607224665609450 173459420604470634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227370606151929290 116322315332028578 242846159071023930 103656770156300114) (.w4 39478186352380814 127303606016973227 5560516110393358 262405358614781503)) (.seq (.w4 10242111875391186 177411061150852465 288408461638698190 214558237453779406) (.w4 317575940039584090 118723528409552198 59746300168313590 131100430284949150))) (.seq (.seq (.w4 233806701622793138 127300994635728714 171634596195540998 48209137596310026) (.w4 267893811251971102 15420347898727602 212491425483966 321518582549643554)) (.seq (.w4 106050772088586774 67203969663961094 347979622618957458 59885633190175306) (.w4 59464490249950282 131100430284949142 375417316796597454 177403596356780110)))) (.seq (.seq (.seq (.w4 925098440632490 264516399624160822 268598903144782718 352352711810322) (.w4 6122254689697814 309416606021255322 80291203229229106 231165115041123542)) (.seq (.w4 70865296295928178 178526824717942862 130819496301104638 177407015146957230) (.w4 166427154811392966 88455948880250514 59604149630864246 202594790712347938))) (.seq (.seq (.w4 60027534810883746 175716305566238374 59322666053994798 366280027346248210) (.w4 332219652505765855 45399202437473658 123356415198173582 2181515120804130)) (.seq (.w4 375420916059678826 166284913918415794 95074682510575566 98175017489729178) (.seq (.w4 112661680186656426 213574445173116166 306879912333085638 366272936324566166) (.w4 120972145607485783 227401671479208366 352352691362685 914959035858946)))))) (.seq (.seq (.seq (.seq (.w4 178530582801097414 40744458855023107 360080847659927178 122653273123398882) (.w4 60311427916172742 80434934477031086 124598001251714254 207666975308715182)) (.seq (.w4 337558872267883786 2191569639244066 113654371786889534 309984306155948070) (.w4 372323793768488858 214701556208962822 117028635723376398 111255851590421806))) (.seq (.seq (.w4 59745269371307946 59041182499538590 104078535992350638 98173823757653630) (.w4 181908780770068138 59322666053997442 178527958658130450 321767636139836622)) (.seq (.w4 321842629233412134 58899882298911037 211465551767342702 321800027385171502) (.seq (.w4 15278867426513666 173188936571882970 70301242479021310 65937332268763358) (.w4 59041182499538806 213289499757185146 347979622660902178 59885633190175306))))) (.seq (.seq (.seq (.w4 95073535820108874 113373412101654170 39480724552094674 82685437124742530) (.w4 351499288299382522 131917548942070706 207666975312647342 43282191825184114)) (.seq (.w4 186270091610522722 191620449149718062 33574809718825794 15414515447041630) (.w4 71028066559346 45397432910552510 124763789937410206 130675331615490338))) (.seq (.seq (.w4 39476932058229054 43283329759645058 118715643042665426 351497312613767926) (.w4 59604149599408758 59041182499538806 347979622674143150 59885633190175306)) (.seq (.w4 82688636844840010 306879903742888590 366271476287736982 37226661261645783) (.seq (.w4 1204341313575886 73836931515506 288864160884663382 124350257550786826) (.w4 246386294 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2627,21376892507617830883856419219522580121974094258206),(1797,1569455792833663135585256820606638655512202812770450915333),(2494,328066433491065338023577843741882109509642),(2418,40047679119723227243671542062134067230),(635,344404972012503104785809102958948577673244),(587,2687558334950157367616100655208861356284969006),(1935,117615034549108760406884668017588810298367324676294833198717921198286326317068),(72,1282537920148725053232697671691),(503,2687520223158807291180019386221648981067825198),(128,141573583130983555679747279653498626646027),(2286,184318106237102618636440315069969936355757628995759966021164908608),(1525,2687520223158807249089149695933516385259880494),(1879,6284079343706025949732300897423471784237849551183396153093159979519544948705755971588)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2184199393975645 131522883099895566 181906787915470806 375419773644776010) (.w4 351497312557536178 111255851590554230 59604149599405994 306879903742888590)) (.seq (.w4 82729636760194198 309844316055216745 312514574534379558 112663127752904106) (.w4 311532762093259654 131241412598107810 106048585929787694 59181928564591706))) (.seq (.seq (.w4 59604128112510626 351502591068938770 177407015148524346 104332391339070406) (.w4 294327987497666814 205838564773006494 101825396094076934 346435783854721874)) (.seq (.w4 82729636594651962 111397250404788205 112663948074491490 338584347399492222) (.w4 87330444279226245 95211507242313846 228775073209714670 94512673264568018)))) (.seq (.seq (.seq (.w4 101122090904913586 105767484629911262 173745735968295526 59746059638082286) (.w4 343761763140568722 294355925396563546 43280422059578170 82688821520443302)) (.seq (.w4 103796618853287834 178675688331742338 215690836632643754 70018740905380962) (.w4 123639784257554390 120551990427058610 89167994337175290 125471115309812230))) (.seq (.seq (.w4 103797816928707870 348793477110500482 366272751657101050 173887826324923799) (.w4 219624353138543854 59463725851680966 174447705316723926 302385293717735062)) (.seq (.w4 334327193189949970 366272751731281150 307021569150066899 61293540770260978) (.seq (.w4 94508094711072866 105908213481014938 25269360964079130 351922441366867158) (.w4 375422573909320694 117033424423686970 177403282830855298 168256763462750846)))))) (.seq (.seq (.seq (.seq (.w4 114357852091558058 182895322034408890 105211844926575434 173323502216485222) (.w4 103799345944923438 166708968883031170 105769361584099974 72279242322807886)) (.seq (.w4 346471689931261602 116464044836067689 115625036023933186 205976991786411638) (.w4 110833858111147054 345450655680890530 375426233217785442 353747587653764302))) (.seq (.seq (.w4 334327356337365202 119426090525592830 125474881954451018 351497291093185478) (.w4 117591843143458403 359665193596946678 70441249723975314 67627419107657658)) (.seq (.w4 114771887872870122 353747587824164450 178107120587579998 117033424302576598) (.w4 120545097123827266 119419673852061078 123613495949464498 77835549876934)))) (.seq (.seq (.seq (.w4 337420265196426062 59182577072543842 312509403384188174 113373412328023882) (.w4 120542863844114510 125471115309950358 117033424302576582 128707871448436290)) (.seq (.w4 366274727578373694 33706922859603783 222864141560122938 350227045861624422) (.w4 175720639428503278 166849379995423546 352215401700498 118294998130427178))) (.seq (.seq (.w4 177403175648564178 9646850099620010 326725852465005502 313213176621244830) (.w4 257058441968025946 166708646797450386 118295307294812590 334327266156422758)) (.seq (.w4 173182768838675710 271105146809026602 344599513486134430 72275501442602758) (.seq (.w4 59744895697618858 350658140555511442 73544896238920286 178670070780070142) (.w4 117033424425919478 366274602858255282 280562818318115527 123640939473082446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211461999761369530 93664060628864078 242846455476196154 313672592139553670) (.w4 280566864185200025 94227152315548086 70583318652461230 72975130113673210)) (.seq (.w4 123639784106167070 350654335041742890 313635298900642250 248757039007206938) (.w4 19492810049659714 257058441968026894 118723528409816210 103799345994206702))) (.seq (.seq (.w4 182617506262879362 323917884502250570 39482150602347394 128715228792950114) (.w4 242846455480651326 177403175664559390 86352912951781546 127018046601366110)) (.seq (.w4 122517221485380098 123641386134347826 89168093380414534 117034678476803102) (.w4 128707871318938578 128424162972732990 69041184984079094 323918017531545606)))) (.seq (.seq (.seq (.w4 98169687541355394 132654448006858410 105456414345204694 18123574691964010) (.w4 337991362646969753 18088295644465726 217787217936542 211601869695162702)) (.seq (.w4 128150947373056290 69033943721123890 105767484627422286 60871100522498918) (.w4 2746187112319590 310970181758287934 120549250254578270 182612468326408902))) (.seq (.seq (.w4 118299744152004254 103797336112829314 128426886038226126 351495792146982174) (.w4 173323502216483782 366274727477185790 58055758328271815 112941845142768950)) (.seq (.w4 113084055842260086 117587977799146638 173328716286730930 168257115660946754) (.seq (.w4 77627657840535303 95922483425119858 173182893577145614 366274761776894782) (.w4 252702684047124423 49893116844124578 57913478605899014 48626269195017550)))))) (.seq (.seq (.seq (.seq (.w4 186129286481249278 119427215767052558 319405050635953158 168397539681702834) (.w4 186162430591046610 500670947597881 35685296588391594 186129299328402370)) (.seq (.w4 287882035033083298 64816990068344622 345450655680890530 351493794928207814) (.w4 375422384978074510 324473923909129022 178530948015656254 97751933212886222))) (.seq (.seq (.w4 353784275272272114 124208619189115985 177409351611263406 309695229053936327) (.w4 306879912333084894 248024091344572090 141093865545335806 142360485761454218)) (.seq (.w4 143767826286579806 145315904300060734 250304288202100766 59604149591804126) (.seq (.w4 147004775636476434 144330836374261858 141515884738842610 129658795576332198) (.w4 116603781515641022 75227703028255255 143626891226980982 149965244978104854))))) (.seq (.seq (.seq (.w4 151789991978800042 154323344080965870 157138179749777714 159812277930627458) (.w4 160937065400177102 342072139981593722 116461321884074754 40609429183594514)) (.seq (.w4 155170930284106510 191618731259403354 179797641124843798 68338472445618342) (.w4 117027841154419946 178529144265707670 117595657244442722 183034547622323986))) (.seq (.seq (.w4 70022185715700822 353886220575115358 60027629226496414 174447761257604862) (.w4 43284188758877746 138982528497689462 136730655511088990 135041758542237470)) (.seq (.w4 133352852708069106 178670298228264638 134661769801567878 32446268195013557) (.seq (.w4 33847664482911714 313215388592177686 50596894665675258 13581680917153082) (.w4 4603 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2494,42208120912558631534295783533070917771),(587,175120599548633268777679549684833144539925249892950021),(2405,42208120912558631534295787382636920977),(128,205712980196603322175179879588377111024030053462551200268104753216),(1265,4888570807741065876412738241560622),(2497,1544935864179808913851523105870855734280953245084892651525),(2545,11752077068155147674369853218980337433957145162269096707211269),(1322,97253723248423634352403731755826978378752711856661851195227900650369543512069),(2513,180358986792236557562291711485225208465772619092852741),(1812,343030548378399314348762857697368007237661),(2225,33234594543165324250488363536743923743),(2200,2654079994562906313592563070370305766135480324),(645,214028878669236958266401156428747080057509830128246798),(1150,1311376347709715156278826295793789831656008510754738598105482317626650060285443498901412533076990152464496118596548780036)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119004990344991225 203439486239183698 105767673836410514 323909135539704914) (.w4 353893951500389646 132654529841276466 173188936535975750 242846159071023934)) (.seq (.w4 178106931800640834 80575195060048854 353790039170813298 191483804820641685) (.w4 59181808316520090 273393113166577678 130122741104968642 248201287728957158))) (.seq (.seq (.w4 375422324848399026 119284923654411070 43282226001417158 63123222693613190) (.w4 63161361818527558 105766659965919925 59612211240830626 132654448271501130)) (.seq (.w4 173181175570040578 177403596410393406 299992454732687530 43285850801638550) (.w4 130825242891324578 314911255292908466 46939837180216946 80290752139428346)))) (.seq (.seq (.seq (.w4 40463258410355926 257208602659596038 168256806501686158 324473923909127470) (.w4 43282226001415486 344036379027246726 180216014184810731 118994179913226810)) (.seq (.w4 312518616031759566 113088020170607938 79873814223455890 21612569694242466) (.w4 337418130521523338 40462042936181966 50596357572200050 178392615580532742))) (.seq (.seq (.w4 113128934238391566 34414063462977105 115616476211383534 352168197688462) (.w4 99854478656082694 124208682778560394 54965490626142218 5419052613698822)) (.seq (.w4 2181515135614978 183171977915474526 117596056443234066 375427749564978014) (.seq (.w4 242846107583845178 178390201882584070 319404934601053142 353745603391327878) (.w4 124168100795192242 80550193071850 296894946575191666 113373794407492014)))))) (.seq (.seq (.seq (.seq (.w4 130820948010799746 116602754247136178 352906461361800618 45671009390108226) (.w4 124200848568943762 130112841261063770 242847821464020930 113365251648851266)) (.seq (.w4 168256806488311562 178390214822792890 79878272109055622 117596662034139142) (.w4 63124609745364342 177403244358870854 240698036778767302 78602920243303238))) (.seq (.seq (.w4 67634544441364082 15414545397909226 115623592764309938 101122091040835162) (.w4 343753121397278430 337421716816209498 80294196761923258 113787464132398590)) (.seq (.w4 324475731904505670 242853993279852166 178106931609670578 123930798257514311) (.w4 116608162680875446 234970847035467942 119421173025408206 212873658704402)))) (.seq (.seq (.seq (.w4 183178922913114530 183032726756592346 59183341682631670 312511241629149002) (.w4 178390214887540974 344036378974291302 168403247462155802 130360026296816302)) (.seq (.w4 375425236738319846 117591619853030322 217654306445305394 114776908688337050) (.w4 169667621587984002 123886625517669698 93526703287246850 123468605138996626))) (.seq (.seq (.w4 375141262326956942 114208925139148686 493721566517290 80299003010811006) (.w4 242853993219952086 45393283976729522 374995044219160006 80337099215144142)) (.seq (.w4 47647557849652497 34552348534677527 341220489757429054 90153826939899314) (.seq (.w4 117591495241831346 371057860831548502 79870979376747326 306879912333084446) (.w4 31182151155296426 191624499501272606 365706567669714334 90427326049883418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130534125768477938 341221882691790082 178395665010197542 66642059364732038) (.w4 203439391732205934 351212234088585602 174029315479899458 57915063490904450)) (.seq (.w4 297593033691561990 118723395200029782 105769507757954130 288587509454407314) (.w4 312511241576711706 289004434519689454 344036378896179806 366272953594751406))) (.seq (.seq (.w4 371064805613414707 71500519251978 119558422938984470 375427749526441230) (.w4 119280435413585150 178677036942300102 120684881110664963 88323152843050346)) (.seq (.w4 68893433704287054 117588626308008094 366274602858259446 335591953408894403) (.w4 128847088375630018 362479780160277958 314903688793752582 50602297748564134)))) (.seq (.seq (.seq (.w4 212796336178802 40322516672249866 296893843012523094 174447705563277074) (.w4 173323502032071086 248201356189830466 178670289630466738 178105084828652498)) (.seq (.w4 278846529007322318 123920601923388282 256219051016523222 62142595796110526) (.w4 362477185998980858 58761541482124210 229060714145974430 178670289630595310))) (.seq (.seq (.w4 357590230530331454 57639872302351365 234962913994015754 48630375279824306) (.w4 229057514669549150 177411061005486594 353746131716351910 132650217565133710)) (.seq (.w4 58763345425667030 59183414596142286 348116876908242522 340102631123913774) (.seq (.w4 178106931609667330 179800449127786666 114772703801973962 33848454978282934) (.w4 119841757561692550 177411061234737346 168257115660946754 43278570984509114)))))) (.seq (.seq (.seq (.seq (.w4 125897914753523907 295096742864953538 287288707862305137 500494725485570) (.w4 273392937043166378 120973086125261814 119421173025417278 132650217565133710)) (.seq (.w4 58763345425667030 90431220612170958 40747336254295446 272545355490072918) (.w4 41167109112530550 33855708962553870 120123288196292998 229059266950797922))) (.seq (.seq (.w4 345441971289130802 375419043376997826 119278665826114294 168399979321428206) (.w4 178668167883461294 229090882117637074 73967903355904357 59190475741661798)) (.seq (.w4 33145454476984322 345440386371879370 117586186596582690 35685296588390686) (.seq (.w4 123078913135150018 311532813875872986 168256806488316270 117034678451506874) (.w4 178106935958641398 178530948179233006 314901235134206934 352958318976062))))) (.seq (.seq (.seq (.w4 257205334189474938 119420893659733286 191585897322976206 118438862305692934) (.w4 2323223007142002 300299996630289710 123508126461535173 306605536905202926)) (.seq (.w4 119838038169558546 71028063805782 43283768016838678 242846107583850926) (.w4 178671685413049266 102249433949342906 366272863291246258 71028195501483))) (.seq (.seq (.w4 375425262684144982 199919171220378546 270854478375753346 47078276865400946) (.w4 338412110465925122 251710529354146398 123075987983505558 340236896153963986)) (.seq (.w4 308007543404832170 78331435594484942 77197740109924574 183172699451885662) (.seq (.w4 119559938829788946 117596056443225770 351219939221115742 375426615684441930) (.w4 242846159071023930 327127986 0 0))))))))
def a6 : List (Nat × Nat) := [(2513,328071085809345381789701989846844678078510),(2053,1272673087231854372561992654859),(265,85737802186073995613595147805516865540),(2416,180358986937192763313138202301463307670300272961781806),(1934,990424876772970362493878804619),(1688,33234472848704076005737850281254314015),(448,2687558334950157367616100655348474592792936494),(1627,2118745039536302685985113556318176645405196293),(2133,14246876075622338032789979225350244219049546368817643713293492098737201156),(2495,250585392365999502991790878869228925818477531987158789328032060878920427436012583876301144070)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173329115716195269 178671689799239918 353745603358428346 83109272140884138) (.w4 211608011521591334 67625847110702150 352909704175750322 108159197262320782)) (.seq (.w4 343761037021480610 177411061213898330 173329115554976570 90708809662141390) (.w4 353746131888441098 132650221808846594 340138502801532670 121388323811436813))) (.seq (.seq (.w4 340243227139313066 113368095210415554 63124261862713086 177407015387599830) (.w4 333444221981886702 124353036498437602 117034678547456250 177403454818815298)) (.seq (.w4 124317105845505186 119280435537058898 333764414925088195 33848983315224638) (.w4 351220781329092214 376122262828027174 118715643042663938 131240162576239938)))) (.seq (.seq (.seq (.w4 322194774756500686 371339370152266206 25266268464687090 374435882405143042) (.w4 312651850393914742 376124435964962842 131380882846583642 60871263740562366)) (.seq (.w4 351919675408058982 59183556325344946 60170599993385546 344043590270912158) (.w4 117028511169323538 131248503366552878 178105218115246838 279128424890831794))) (.seq (.seq (.w4 6685986365054710 129834342393251218 81419147619404958 285497177153282754) (.w4 302098604530273702 315043915284547638 119145191281464158 109846067157080746)) (.seq (.w4 70441816695835662 68048407536273242 124352267635992802 334887604540351798) (.seq (.w4 117028506874350826 173329115500186946 113374163891850898 334931215731199490) (.w4 78758982915317 166145744177669382 43422929272638786 52988753489626050)))))) (.seq (.seq (.seq (.seq (.w4 275780930499945735 333481526867989470 35687052963030286 43427735153607618) (.w4 119278592996085250 177409721093525138 345583348812784943 318561300067059378)) (.seq (.w4 114771887870646642 90708809570784062 334152977496737546 229199278618640658) (.w4 331510725202085046 113366501777542774 80190323075519106 285915172186558057))) (.seq (.seq (.w4 180779118538458742 261703792800759822 118014034232811098 174447705354610270) (.w4 62278402396989710 173323501941492918 63405006717259074 80442403260662722)) (.seq (.w4 366280770435222678 298152444494776551 54678213127766034 118715866244783734) (.seq (.w4 119281685258245090 212319684334558 33851371081111890 52997781270243758) (.w4 113366501777542774 72415997461107634 333761395433342634 117596718052611214))))) (.seq (.seq (.seq (.w4 67626590439674718 132651746583320946 130253578461841638 114633452430895042) (.w4 331517953621828910 353746131613716114 118715642854451630 178106931663674102)) (.seq (.w4 80579261527992490 90852951878372058 70538615531534 261850354232131590) (.w4 225673844746689826 14988635035992126 104086829753508098 178386087303914502))) (.seq (.seq (.w4 121105813578260074 366274727372858230 240873768453963863 287319553342505922) (.w4 58063806862526342 355346486723746 197948653946865178 257058304528811306)) (.seq (.w4 168400417409538958 182753076961552814 306879903742895718 323918017531545606) (.seq (.w4 39482154897183618 288023060453990234 273949161370619250 130825242894863650) (.w4 29316840439485362 256498030367540050 34417791321572102 7674077913481238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 262413394577785054 122794740642420494 72698349644095290 314340691488345278) (.w4 77759530416933742 104080735013767710 306879903742891082 124208244702643298)) (.seq (.w4 273949161370623994 2754128491515170 130820948175552574 366274727363815854) (.w4 18794727767312591 243725785475646946 360787601749248205 42018148240785566))) (.seq (.seq (.w4 114773640277069218 243690931847635686 270577268390166590 288027887886729302) (.w4 72270626676081762 59181937122413430 350658140598634134 242846107772068370)) (.seq (.w4 324473455628062018 178671689673411902 178113039052119658 130825380615623754) (.w4 353749039409206194 91665991617286970 304073207223356658 59181992975731250)))) (.seq (.seq (.seq (.w4 80574129844193026 310827043333934538 103656770204932854 324474271872781198) (.w4 80609773809372310 173883595771156901 103658522748459426 124175745554910094)) (.seq (.w4 269763994960993778 121110898816259577 62278402661099354 63405736860525430) (.w4 319125783469402007 80583093634272882 350649829749228714 43286662791636582))) (.seq (.seq (.w4 375426997737956358 242846159123452730 178106931609670578 366280108955210626) (.w4 352619259799279 257057024671810262 166286477282060146 14573770076951506)) (.seq (.w4 6685986551539607 122234290388796818 177411061229227478 15136719961556614) (.seq (.w4 30188395378052502 262413037825359874 30225168938379694 362196694467415473) (.w4 191897242557285530 38211840887823714 80581658892112586 230601890418596658)))))) (.seq (.seq (.seq (.seq (.w4 97752045110103238 77764366709361826 177411061005486594 118293499057999102) (.w4 350649906908040066 79879320205599306 59604149630863134 102247587084045158)) (.seq (.w4 178534869210957490 43282213005104086 115203492475676842 375428311988766962) (.w4 59746300175258546 59041182494426782 306879929513479002 57783619223922858))) (.seq (.seq (.w4 274754966781110326 337140637051587858 62419337600640478 80436759643366366) (.w4 102669816729504710 60309134108984978 366273099744216750 127162005239801199)) (.seq (.w4 5566344381014030 262413037825359874 14988609429243050 6695319403693154) (.seq (.w4 125890604892618850 177407015146957230 350649906908040066 108167314853275294) (.w4 178675606698264210 118298219156801158 308856057134126022 366274598731453314))))) (.seq (.seq (.seq (.w4 363741538627525579 52988985234630130 125714684062139562 230602229615896886) (.w4 80435118965859294 122378725927459159 123359911103632982 39485655318600250)) (.seq (.w4 55521860639198550 273383853178422438 119280435344121126 273946841840817106) (.w4 228242639145075650 257197762419698013 228217135483002130 374291356761654894))) (.seq (.seq (.w4 58765540019209698 119278592811674030 104078535992349638 182893939161769710) (.w4 175720179839470858 59746300225988422 59183247094646430 60308610163213966)) (.seq (.w4 366274761896560302 16121209417800651 498686512005514 168256806511782166) (.seq (.w4 7284782109098998 7257427448374165 124484565683867226 364028193366805882) (.w4 339053994 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2416,280425904531708644298994568489974752706591),(2369,2297249009923169019260145720109334371351388165),(2513,40047739966961106175424168336523001902),(448,6021546972363630438963646359521264453150711936),(1731,174245675893504866149371766312769635311620),(1916,4056957341694985924464136396734523),(2491,40047172057014812397659113797867536430),(572,153415290290314151778275020799644957039021948816982021),(2533,85737802186070670292809927236629274635),(47,2430954110853571368908376987736715842665291787),(214,63477654826927149230619656088367390725),(1778,22016165668116948984538323678779112193374344970286),(2586,385683656247025284663086145740890356595472644521807827133841820778354949851820748354129386014989387409198085115583956914101370367979769982812166)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 339811999539603561 311532813875875450 375422698520255434 177407015148522750) (.w4 118295294354853186 182893939164384142 175720179839470858 59746411895138118)) (.seq (.w4 59041182461396638 367649143970406930 129835562397795326 124351949872762278) (.w4 375705762786122546 77764366567285726 119419381783398914 117447888703261570))) (.seq (.seq (.w4 173182841975547494 59604149630863582 102247587084045158 43426880389842610) (.w4 366274727373245954 188236410038814883 274941784024352378 288583501929716766)) (.seq (.w4 37086005651117638 35684343087169538 77761437340075490 131247824804316370) (.w4 118715643042667466 119278665826114294 308859119216956358 250347985393881986)))) (.seq (.seq (.seq (.w4 360507505309584713 58763315544261590 257058441968030326 243372675947893426) (.w4 119841701550424502 355864559855012002 117028510980974994 118295272995097902)) (.seq (.w4 59745501288270062 59182164761708190 60308343875241614 58760669601531566) (.w4 129516047858992334 287326571319075574 288020041144929822 58063957152304494))) (.seq (.seq (.w4 46513750648751266 248198405511512066 168256806501689202 118717485583635062) (.w4 60167116989336898 211038632004621382 59604149599407290 182755267555303954)) (.seq (.w4 175720179839472718 43278570984379194 178114087024139882 15135186949351594) (.seq (.w4 2333221767675906 375418304641837062 207628888552182706 262408815872508062) (.w4 185425444140816250 39476932070020618 113651429686054290 375428677279753146)))))) (.seq (.seq (.seq (.seq (.w4 242846159071023934 182617506227622834 67204162956233326 102247587084045314) (.w4 90707147399694458 59745269379307374 345867959113418398 43278570979398530)) (.seq (.w4 355901101441097322 27796497935834377 244538771333645266 177403390435200414) (.w4 130540473756325247 193584885716555534 6404416861700866 211108417831070))) (.seq (.seq (.w4 39484873694059662 177407015300964346 309563562464837710 57774002801841110) (.w4 42015996729558554 114350448422356446 72977625584575206 288027887886605666)) (.seq (.w4 319272439446048110 119280435413585150 59322666289400046 108159626801124422) (.w4 211038631950222994 59604149599407290 182755267555303954 175720179839472718)))) (.seq (.seq (.seq (.w4 58763354015601466 353747287156262094 226069335218918342 114777461762133174) (.w4 355893422218087758 240883384725079297 114357977632281586 226105634935612134)) (.seq (.w4 12315808035576018 262554127539961870 59471014247076786 72272284590868118) (.w4 178534869210433186 116327894319826566 366270930849563586 80292613105539))) (.seq (.seq (.w4 370216627004316814 212650327222146 319264025323055502 242846107772061318) (.w4 118295294354854834 114637124653354250 306879912333084678 182893943365904110)) (.seq (.w4 353749039535433318 319309354524807994 118717356733703097 59745501288270062) (.seq (.w4 59182164761708190 60167116736497294 338791559099649210 76474054934970) (.w4 168256806491990294 242847619406172810 306879929513478514 192853239267660754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 288589433381522694 15834099215040954 18788521565683714 242002056389272158) (.w4 309975351091602358 113649011545673338 123077173620712166 178675984917269882)) (.seq (.w4 242846159071029678 80436909987271602 93945857797465758 59464490179299550) (.w4 114637124653352598 306879912333084678 182893943365904110 353749039535433318))) (.seq (.seq (.w4 282364330561049402 295767680831653130 295796238083236422 276056873550159985) (.w4 169238442818737874 34554693487239382 80562867077554 131343852641655626)) (.seq (.w4 166425660090816922 43143936765793778 71590973473318 42432427915287370) (.w4 130263972349150166 106049320389650862 131241206197716642 93490910160561358)))) (.seq (.seq (.seq (.w4 331933307001971826 211469065050066538 124342341976526374 17810793694307170) (.w4 253257112680071322 166990169101772054 375422333436891782 90708809570782510)) (.seq (.w4 121255463239749266 278424926194832306 2463372309533910 171347894430901467) (.w4 257206803279058142 252697804932585058 212873722665022 2187694380652882))) (.seq (.seq (.w4 71543705246366 258751054427522586 113649011682903242 124343798131008230) (.w4 774118474589402 360083527790435342 121251378531206626 211045607044359374)) (.seq (.w4 95075812090120722 93944710938430466 182612468326403338 59744869896750746) (.seq (.w4 60167086924572262 306887518720034446 118715642854320558 178106931663674102) (.w4 104078535992349570 366280014430676806 76071041550687179 25406632281441938)))))) (.seq (.seq (.seq (.seq (.w4 118715543999809274 77900654475416450 279297197495658666 21466150251206266) (.w4 42013780608484306 366094047805771086 185427127782409642 178530947960997114)) (.seq (.w4 236233361366100183 236268506908659010 21466149954978581 62279055227427766) (.w4 90146018699840842 120972171491745538 309557201771629910 28219556590457814))) (.seq (.seq (.w4 26952639916869002 50737657740073530 634579313950734 353233196877106) (.w4 43559865659229482 21503065400087242 180222478062912517 125898829550657510)) (.seq (.w4 375417905507933002 43561897034716082 178675688402912734 10627091267652758) (.seq (.w4 353615433761806 42011933675947306 68478774991625602 60027680619570906) (.w4 94507665215917110 90707246419614730 77900654475414818 62840402080016554))))) (.seq (.seq (.seq (.w4 80435097749627758 271695140756980446 331236438835170594 94085869322176146) (.w4 85360020541082210 125610109222717962 201194279298207222 116320567093435366)) (.seq (.w4 58759183656092382 177407015146957230 309554482976852878 43563417449731030) (.w4 45530267800110558 46513750692922530 50737292629312662 118298150440468494))) (.seq (.seq (.w4 175720639400969994 250304554516550458 119285816877983470 25871691248899014) (.w4 10064987702501725 123078913064510898 25834836340188646 43558263394731786)) (.seq (.w4 265792193861715242 173182932183883306 119421172901942078 118295221395197246) (.seq (.w4 96056795725237122 43604614999907274 274791189457213681 257480332567976094) (.w4 13159348185794158 51861994252866846 5407 0))))))))
def a8 : List (Nat × Nat) := [(1606,10478313633852185354245),(2528,86402079867129304596399709492296623412557589529945502460193938360424609570821),(288,289609796916338323573903561124092828885649919633965120),(2101,5731596434945673636945677963176920837972533265),(137,92156089817686061963236054587618455997994616194659413070966923281),(1978,6856157625296202935174164549705740),(2358,6856157625296202935174165422120977),(1335,92159203260146813757073343519696692381777214282471087382584311812),(1778,40047172057014811770456285801162997806),(2613,34897522309782226003666679675237770314861981065248),(1678,285880502761899330958159490362916928595627569844969544),(450,23204148714594517389565727719304264113593399730222),(309,40047172057014811770456279750627819566),(1351,66400545109140286569737416432705832816193149340617143255211691676741274380887997225680901)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 222294869341836573 365010692606066710 113367691393180478 168397539605284050) (.w4 34411834381997343 279297297483632214 334040430800995866 190211884554585258)) (.seq (.w4 131388562524806178 14992517617878926 177407015160188418 11048324761820195) (.w4 129097267211599894 261562183517543426 242703553277401894 28367127307945330))) (.seq (.seq (.w4 49330257072423098 70388071859466 54959687913897990 171634596350728834) (.w4 169238442546634374 253401895957239070 121254900386827422 124343471827912590)) (.seq (.w4 126181382792348882 119278665769888174 331514564909272214 177403613545171458) (.w4 63407788987623594 94789612639035866 112811321378278014 118717485355312442)))) (.seq (.seq (.seq (.w4 175716189603827010 80434650819923234 250304000393815790 335353428071622470) (.w4 78445481368097 330953964491580678 131241167598716114 375418283292697806)) (.seq (.w4 174446050933704162 313354901982614578 43568485713776130 80439113283864742) (.w4 118293022303004398 118715643022480258 119278665826114294 309527718080615366))) (.seq (.seq (.w4 79188790416046 374858202430506522 314911303661063734 212650327213654) (.w4 48626269007194530 178388411119768314 117033424428667858 177408831918645778)) (.seq (.w4 338266428493244586 246086741959314578 39477322899727070 356562200094903650) (.seq (.w4 117028510984907182 60870782687971278 59041182470703198 366271149599427418) (.w4 2327273321177823 123638937974153558 178388389644937618 106049616673703558)))))) (.seq (.seq (.seq (.seq (.w4 178675688303167138 37084691215361310 177403433119319578 189089553803154067) (.w4 123641386294643170 288019336493727878 81138840965940322 68755367737886974)) (.seq (.w4 5568715126409734 261842103815831554 104083733036997926 302384949991771406) (.w4 128287510049401262 43282213005104086 353753879902096962 70301242489375998))) (.seq (.seq (.w4 65937332268763142 60309134108984978 59322666027386542 215366719098921490) (.w4 120545431963240506 215374639015077982 128538096591898682 207665364699256698)) (.seq (.w4 211108385200702 373025995177925906 120542863528624190 3448272590807774) (.w4 125474225043481182 43278570984516014 59604149591811734 213289465396399106)))) (.seq (.seq (.seq (.w4 273947331467741838 309844200040500514 98169812043113758 366278678676702890) (.w4 355293552641877655 117028309112918706 37086005561043039 362187997149462866)) (.seq (.w4 290696772197491294 34552348659617122 114633439812324794 309839763411510934) (.w4 375420426479799586 58763353968807234 242846455355085766 177403175666656542))) (.seq (.seq (.w4 59745269366720462 59322666053994142 306879920923282150 218362061259253930) (.w4 117591658585331014 347552316549301846 178388406586379758 57914861625480146)) (.seq (.w4 33848983353229318 334325822800472494 372577923709340926 289012281390474266) (.seq (.w4 117594158300862526 178388406640386450 375418283293873106 80997277762160098) (.w4 85360020502161282 128004647752108558 55528608007657754 42010155526455646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119280156259065434 43278570984377918 93947687509626434 375418283182982818) (.w4 59464490249946594 179838503684212374 257197762419698013 179803439488769298)) (.seq (.w4 347560455394364706 41026363029653102 33848983353229318 119286478303333946) (.w4 334327351920234046 353747596193500414 104115992457190134 41063802319084625))) (.seq (.seq (.w4 59182693069691565 127870249599830282 314907283571674678 57915166581008550) (.w4 40321296856581534 248194205270877206 178670289630466738 48628481032393682)) (.seq (.w4 48067266188616990 122479379525740974 128571089440939778 263960196904452098) (.w4 69598246606410578 70020128437242778 343753121397278514 74100866856461914)))) (.seq (.seq (.seq (.w4 41028751067252622 119419382024045910 173329115429406342 120543555079834330) (.w4 334327356172609598 94973798085364990 335595947738205749 58055762337405498)) (.seq (.w4 503123244550626 42010142536695818 271976615776816398 273953812765548198) (.w4 43278570929326730 178530638768970638 362473079974073294 117033424428666554))) (.seq (.seq (.w4 48625722511954866 500670819141238 33857732107633654 119427215783169594) (.w4 178670289528493010 94968034183030046 123641437859945321 218501172013501630)) (.seq (.w4 263536661505182926 38078125632324946 119427215740044630 166849379874311486) (.seq (.w4 132650217565133710 68474232122184662 42013969356753414 93486361790189122) (.w4 114775298044667890 197950805710933434 48633162677823494 342346936219929430)))))) (.seq (.seq (.seq (.seq (.w4 82689560417604654 101122090951181410 60871263740561874 59181937179298406) (.w4 42020682591445854 68471543519710478 173323502216482362 58761541484350766)) (.seq (.w4 334327356172600526 104078269711060222 178107206602526274 348160539636606790) (.w4 120550882232962457 67626590377283122 123644023518463722 226101984353650630))) (.seq (.seq (.w4 50737558970893970 345440541016130834 273386159614525454 125478094751597506) (.w4 128285860970302090 242846455355082374 132650217565133710 178390214822792078)) (.seq (.w4 177403175666656542 31596417701483462 249598710958851462 80997141178681854) (.w4 319126161362062746 279297224395787834 362477701311568626 166848207418501550)))) (.seq (.seq (.seq (.w4 41729526462091914 71616652182270 42011933534133926 46513750692928898) (.w4 168256806488317546 178390214822792890 242846455355085766 271695145052079522)) (.seq (.w4 334325079804808482 362509999546509126 89027115132062305 123641386180087322) (.w4 245804064298435278 90286627392261474 375421161052768154 128285843549786938))) (.seq (.seq (.w4 42015592858587778 125474881954454914 81138015266116530 89582016560958042) (.w4 127862071970564622 251292925229338166 362473230519703834 54959760924023354)) (.seq (.w4 351858764350602 46515163722219522 273953812765548198 94932798272513014) (.seq (.w4 132650217565133710 178668034656242574 334325822911878098 178106931827904062) (.w4 242846107583845178 178149653649363890 253257116791808125 353783996143443242))))))))
def a9 : List (Nat × Nat) := [(1351,3204964896747887875715178915135495),(2351,20463320171642564267264721759602249426240279109663),(2231,120901474215450482494808206),(2583,4158235668007643962857336265195525),(2148,2609459443035817482814339215585138316293922862),(291,2576175537318159629168470183370781),(600,6792012708210747004525444433472609904049106641052345050041711706969063440),(1265,596749366179329330616788844590),(2513,23202765913202843524310461185127070434362398916613)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 353782505787696965 33713627164122893 35678278309052674 298433846462817567) (.w4 313926381959716826 124211624691696042 117034678722176286 117589747246373622)) (.seq (.w4 345021562784392802 334358176774820670 239755891346964513 38491744198140486) (.w4 16255830612705282 121108493636144722 209209646074105046 334325552491992490))) (.seq (.seq (.w4 99719573679181006 311667138983175926 117028635723370126 104219084501093678) (.w4 118300379581582606 106048646066932826 59604149622741406 345023237982331410)) (.seq (.w4 334368265778434878 279725204886855697 14566607101566414 279752267508944054) (.w4 373733612466546657 374019455466677418 124772723514737066 35678278624943886)))) (.seq (.seq (.seq (.w4 130678617077386918 80437644492216730 118715643042669854 97464286411561718) (.w4 344739641079303058 230742348477041954 306879912333085390 173328746183206498)) (.seq (.w4 287149864726631366 35686284425365098 130113133013435874 242846107772068506) (.w4 58761477059842994 114068191953983091 212876779226336414 124064049515274374))) (.seq (.seq (.w4 294918965262483462 365013471694487554 166286477282060142 117589747191720366) (.w4 58760497770465082 346004916915476338 97463874004392346 181484635611007942)) (.seq (.w4 60167116765598762 97327014913836242 173188030063904418 345021562944164786) (.seq (.w4 371241487847461694 171355685528476437 34551497959867534 244849370418318518) (.w4 375285959763500521 43418896037911318 119139848115102155 49050968262776738)))))) (.seq (.seq (.seq (.seq (.w4 116602106573034518 286619894651753206 117167603446127706 40043657394850706) (.w4 52531769747113334 260154645445935122 169101265703607062 10353437472133850)) (.seq (.w4 313924255643402622 292948129403568554 43428843361865158 177411061014400638) (.w4 95634711891741950 79870511174198854 345724610329643782 181628173375705914))) (.seq (.seq (.w4 80438511953970834 97466000259615618 306879912333085638 287150990008060818) (.w4 35686284425363458 33849159209518290 212872822621666 287217758399437882)) (.seq (.w4 55389231836890569 119280160496359486 58768087170719879 84234919421314423) (.seq (.w4 75789755292650702 125748956756121530 116602089324223306 355158999942627330) (.w4 344740053441909422 211179197659286818 119426318101579410 60309297431909414))))) (.seq (.seq (.seq (.w4 52991519371757230 80438512248619970 104219346475748226 180780875167237766) (.w4 95634720574737750 59604149622741406 345023237982331410 217133937977791294)) (.seq (.w4 169799790489704657 218362006636797430 269301190458808346 126320835819148306) (.w4 371196158526169586 80434689592855838 334325543627593330 344739447795030430))) (.seq (.seq (.w4 117589781537425058 306888644267280030 117028510980975022 117169373088255278) (.w4 366274748822915794 122793710027711775 284932337554882562 82404292769160114)) (.seq (.w4 87753760431737138 34276564281526714 130119219300207854 366274727373114246) (.seq (.w4 287745824431966503 25269416687767178 49893022549609686 118717485583631670) (.w4 127300586728368439 35965354217380746 70878038002930 180642087561275702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 375422342028269214 117167603446123774 220468456022676518 171071633623944070) (.w4 109285702756404494 121108399160501814 106049092729768158 101684641462290294)) (.seq (.w4 74523624760870762 342628527160494162 242844432546599978 63687323731166954) (.w4 177403574935029918 115619401026013479 265927042935622078 313920394634403578))) (.seq (.seq (.w4 88453956037185210 59746854228265182 109285771469719270 342636240975628198) (.w4 118295075359761974 242846107583850926 63686894073220354 177403574841446030)) (.seq (.w4 178112802759189790 60027242547153191 352769275711653798 116604537528980666) (.w4 353752290805490498 117028510976381618 95773804467653890 113373730104871070)))) (.seq (.seq (.seq (.w4 261138411835687526 113508312965750523 87753378094323138 109293420804377046) (.w4 342208440808179622 117028510980972514 113373730104871070 366277282756624998)) (.seq (.w4 191622708525311155 116602652125111474 178955986612322314 279016118836728762) (.w4 39618983814300050 261148096942112790 181627267191999742 43420437942176918))) (.seq (.seq (.w4 117596920010678011 375426761469665018 119423169946129210 178113494267792274) (.w4 177403604930596466 109285732938058023 117169248628581898 117596618136196138)) (.seq (.w4 115617678789380838 219204644721462510 357268047797494250 124206148608393650) (.seq (.w4 91133255522789306 82405298003183514 131100941196920990 117028506689939886) (.w4 113367227384271910 178113494297675538 101832264010467623 313072357633233754)))))) (.seq (.seq (.seq (.seq (.w4 77618827288713758 359517902090603010 181627018049693574 63687173174004434) (.w4 122761056624118434 275361329387085754 74523787989296490 105207657112870830)) (.seq (.w4 67204188665223662 106047984607233730 94509013852032090 116462996826424978) (.w4 101685959983433446 315466668695423826 118300362624280418 117028510980975022))) (.seq (.seq (.w4 181627267309047086 177403604930595538 186655382416204442 292213338926555970) (.w4 173328669042871450 115624248783115306 74530557088173426 14573457666544610)) (.seq (.w4 228916502092778954 109293420804377694 117028511169317650 104219084561124654) (.seq (.w4 131100138030565138 358777317521036210 74495373613016858 77934349190490) (.w4 329540417672389434 113367227583760466 91131494479628050 342311044361296630))))) (.seq (.seq (.seq (.w4 74804176323027914 103373491286116010 109153113022071218 194432630584320490) (.w4 343894142472759226 119558293923629138 130114322784520350 242847821199249038)) (.seq (.w4 97466249157612466 95773804404083602 313178878193640734 118291326024353514) (.w4 244780192508094894 241164558002659518 11050180021651178 261148096942112790))) (.seq (.seq (.w4 311673224738310438 119423169944562094 344140859343179378 117587487946378530) (.w4 34551519677846222 192040093282274458 343894142472759226 375421220957391142)) (.seq (.w4 177407015146951482 113367227384270082 178113494297675538 342601152141919878) (.seq (.w4 175153123670040478 79734966482699930 225253101111543718 104219084561126206) (.w4 209816726 0 0 0))))))))
def a10 : List (Nat × Nat) := [(2513,174245675629845926143123261239928872615941),(1987,1427420572267070776695777348735770905014411268),(1436,18910463531609204674735874096020015791575535403072),(1739,2497856346449163238336308688558601157413675012),(2162,212282543037490383801785595593235497647434227683106478831813492740),(2172,2497856346449284932793930672386150379555233823),(2040,11693429362043736439740959580199733269446441631790),(2081,41208664327283545997242577914664910908),(349,1373211048717644261289336309212891919293784942594985787438),(2375,40047151762218251828725874793663430702),(1381,5132038959912370781112567652892814),(1659,60485958838137751295025973396490240005),(2341,628946386002728204610389131406),(647,328066267236091918980516524429270332162094),(532,386142802033940207379164481606465556575769871383781405),(585,1477480615911967802059815780896054372885306548632336990266),(2542,328066267236134009850206812547021525172270),(1600,22016310625683829684130678487434894517901097746478)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80434397379631361 195558482269808810 186691832453597238 124071552818152038) (.w4 21711509734495154 25268476151267334 129556428109188638 16688540066317310)) (.seq (.w4 166991246982709250 117167603446125490 48067068570441850 212490369739182) (.w4 178955982411078422 115334829205163706 79874308146924910 68190360448075726))) (.seq (.seq (.w4 101968096382748394 48063461057692814 177411061007323898 97466253450351422) (.w4 225253938612602642 68223822574724998 25266332875427357 353753029380998142)) (.seq (.w4 120964328832574046 59745050303602234 352347188011273042 11050180021520106) (.w4 77934329791078 68195282715484990 177411061014398162 117167581969716030)))) (.seq (.seq (.seq (.w4 58759844966634538 356002350999472366 172343805931522962 68190081308367390) (.w4 91138443739342726 97466124718509310 334324826372639634 26110498920436678)) (.seq (.w4 354590002492149194 117028635723369762 223987759983725802 62139391530309906) (.w4 117028635723368170 111823297209533430 96204894550689958 317433428620937106))) (.seq (.seq (.w4 43421103695669178 242846107712693398 97464286357558194 68225665107822354) (.w4 101970724902734541 173328720571206446 100707015635604522 373873133494439166)) (.seq (.w4 105208309958118726 275074949624833834 11893900465480698 317433407133647002) (.seq (.w4 119419381783403774 63686893994839298 242853477699092550 59746300414333874) (.w4 181486276510288610 168679889828680646 11892319949358234 324049353289826634)))))) (.seq (.seq (.seq (.seq (.w4 2463372378574138 117870642350065322 306185356254980046 77903931554202558) (.w4 114641179107724578 173188936343160722 177407015146951486 97466253510380802)) (.seq (.w4 95773804404083602 68225278637450526 118722128203159153 202208230839491318) (.w4 74064669252425 68617495228647122 117028506874350862 77903931554204962))) (.seq (.seq (.w4 177403063727360674 109715551937538295 98026656434816682 103655537781712386) (.w4 324476449444006578 173182893291015822 181627267194098494 95773804395563730)) (.seq (.w4 91131073666426142 26107833008424851 270823087483981122 45255553117394590) (.seq (.w4 121668016405544962 375426224638205498 35678278401068286 294111382693547530) (.w4 123219620346405261 168539170514207182 21604336399093434 127730727515390458))))) (.seq (.seq (.seq (.w4 55240126835168178 309559688614969854 13440745833570710 96197687662804994) (.w4 126456092992416174 62281752519708206 25262836598115802 189370749639134594)) (.seq (.w4 58905143727557918 175293874222337350 96619255824586614 59744869901207502) (.w4 171076873288747850 173329673845019386 181625304393387262 116322456910236370))) (.seq (.seq (.w4 43420695912451342 177402058980527626 342627255889731751 232297977313298242) (.w4 114771879225789826 132653619210292698 117028511169324870 97466253450480942)) (.seq (.w4 177403463133234386 232332096202015122 14573165714285149 367119895333999287) (.seq (.w4 121671456379962062 65094324875760902 356709620429424290 168536949852022558) (.w4 119558293924551314 46936384026778058 70392377573882 35685927875453758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177411061014922450 181625351636456254 80442446194608850 294109347045379342) (.w4 27377266376376821 248057732606794246 116602089506147830 47499450147084122)) (.seq (.w4 33145372887818702 774062638433022 22307555477225474 166990727462322790) (.w4 333767069142032990 97326422200882038 342628527160494302 170930900185055770))) (.seq (.seq (.w4 104221652943834402 58759845066378390 117595502386676674 177403175447760130) (.w4 172340232766073262 260438319345248030 288589403362100598 261138411825333786)) (.seq (.w4 58758934377342222 117028635723374758 97464286357556526 80442446178223890) (.w4 294109347045379342 96337883900877341 80442338988722706 63686636290901906)))) (.seq (.seq (.seq (.w4 97466124718515486 286446177109609362 309559899022500890 311523519499803362) (.w4 33848983277476254 131804675877310074 112663801900377670 353464021033225542)) (.seq (.w4 177411061182965326 117167603444552510 104226974356408558 115194408715921578) (.w4 76607442322134 26114095008779642 117167603446123774 48062941096903618))) (.seq (.seq (.w4 18931647092428450 375428114517397114 117869633014662802 101966133617694582) (.w4 173323759675057674 319414516692093842 177407015203841310 264799347444718215)) (.seq (.w4 188835558051615990 127579304155873881 230043106350012322 783812235300442) (.seq (.w4 188805613619978034 124484209226878330 113367622539483782 311523519298077634) (.w4 80442446211777878 375424124404433434 117870083956999994 59746033973531494)))))) (.seq (.seq (.seq (.seq (.w4 181625338961660754 356006263664481086 177407015349330806 248439289952799634) (.w4 296745000655323646 16259124035162738 221498091971454 235525863998685186)) (.seq (.w4 296749042369635374 121386880446434770 118152250476797638 189650270409397082) (.w4 174728029298427522 70301345502140278 101684658605459258 48062430265543506))) (.seq (.seq (.w4 173321826988790526 181625304393387262 63690441656568530 131802275249587138) (.w4 225254329474820074 104225857886955326 242852739142063046 269591464775750578)) (.seq (.w4 175299374978927938 299420903032170702 177406547096833230 33849309531278590) (.seq (.w4 775076290046382 342450514778596158 352339465450755690 124484209066320798) (.w4 262686528511607734 117028510976381618 117589352034931754 130394371784772254))))) (.seq (.seq (.seq (.w4 299384843343696818 117868082764908262 117023498801447290 35717560231986166) (.w4 320816857911207429 35680752416262934 119557516536124386 42715504913751534)) (.seq (.w4 317433407133647902 173327723894086910 97466253450480894 375418283216538894) (.w4 80442446211778018 356006263814950522 334327338966262646 319520255671606006))) (.seq (.seq (.w4 114639834782962466 95641910207129578 334331651091277702 97466124718508946) (.w4 215684127675487174 34411834199680287 229897369554586842 123641789875816342)) (.seq (.w4 74946270963106594 355162191191801858 117034678548107914 88457121460849922) (.seq (.w4 109432762427967138 345023237982326330 128424283176375102 286579166652208050) (.w4 331590022 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1600,4888602994786734768156518248439854),(2542,180359169636049163404736015176650445543366480900874271),(684,589330188535066359158241747086),(2175,5132046387855280679172738229846155),(1436,22016176818489548594685524261794942356996211089472),(1197,47525661293826959196498222799514738698),(2371,103678890736661704958166322080992086550791079950106138306576605230),(1341,316951038063998052526809522181),(2108,2819512457265575773685809949253637),(740,596749063763294396231715389486),(2375,691493817019075297417483524458907397849134),(571,11249835369538251661745438705646227480285371507048880432996357),(2529,25812815547707220504615093627010794715043577232992333937737745)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14989867561985925 211770077128583 255658265497771098 122513227035909894) (.w4 224832039694304210 116602106585749894 304344820758947718 96197752036065706)) (.seq (.w4 89018546684372802 128566150414405050 117034678589397402 117589145954880770) (.w4 88456378418531618 115337711143029434 59041182486962650 118717361001272722))) (.seq (.seq (.w4 334323696825994102 59604149635714618 173182915024331282 104220029325217342) (.w4 80477836784769782 355160404156023397 306562098817602362 122487587167477594)) (.seq (.w4 86063819614004266 116602106478267958 308718545050468386 353462204187738150) (.w4 89019925296128730 174735021483429046 312374236424247126 80996900672310626)))) (.seq (.seq (.seq (.w4 125468795941096662 181625304391821742 103656770203224786 115337341767060078) (.w4 59041182486962650 118717361001272722 334323696825994102 59604149635714618)) (.seq (.w4 173182915024331282 242845716700007998 223388034380665778 16258918793152550) (.w4 127015740233547802 112808134425644246 128563865284445538 278316751966634002))) (.seq (.seq (.w4 171356265393888154 355160473030434426 34551128776572930 120545432010949042) (.w4 192747616212815122 80434229910378466 304911288558880390 117034678512061478)) (.seq (.w4 128426873077697794 95634712008788882 194291712755836514 345021116057064370) (.seq (.w4 111255851596977094 106048667541768966 59183002274432674 80477836905350798) (.w4 350938236776028161 345023237982325458 96618194972513086 306879912333085638)))))) (.seq (.seq (.seq (.seq (.w4 15418280889657514 190492114003365274 115618073687693722 128000962851835322) (.w4 180777469156334410 73927157547014 355158999946298742 119420846414959282)) (.seq (.w4 72271936624856354 120543275863049862 100704087557739878 62561741606292974) (.w4 117026797247335694 173188030097467822 306879912333085390 177404893645444498))) (.seq (.seq (.w4 67952200246693166 269870956477220389 255374363974243030 128572635697060894) (.w4 52006124966972338 269906278288131694 294248035553976489 127862634626746969)) (.seq (.w4 123638379708090394 9366015963628526 320107990644366050 127024561869890118) (.w4 115618322807724762 67912501964643830 125470544097381730 58758934377341426)))) (.seq (.seq (.seq (.w4 106048152107814474 59744869928078030 95634733438405506 345019771676724494) (.w4 173188936532305506 119419381783401278 178106265947671810 242845716700007998)) (.seq (.w4 342311212040917938 353323296630967014 194290484335552294 173323501949887238) (.w4 95777403650116910 353360576740658054 26114996950344285 263083753908142338))) (.seq (.seq (.w4 102531183767658482 25265585471167158 198793143311731926 211121264985486) (.w4 254252204879971942 166144227973605806 296717569914114734 118152250476266190)) (.seq (.w4 211705894958344622 198793057364279454 50038372708324510 180925800194051654) (.seq (.w4 18935409386918926 103797520575959806 15281474343210570 166146018924891490) (.w4 280280054774406203 233562282239006198 21604675492845322 779512946950482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 261148097261010946 166849427235478586 106049341866052862 173328673102431906) (.w4 120542125129925566 127973321384463802 202736090791610206 8377804231870090)) (.seq (.w4 127022925487475554 115616617641741226 375425516109110922 178948182558315442) (.w4 44266756076573666 156856730543788430 154604874895004006 152212255986094362))) (.seq (.seq (.w4 157982432882921682 159390602336735406 160656380739522714 162063716969681006) (.w4 163471057494937678 164315443771281454 164878359532212234 165159782803115998)) (.seq (.w4 165722694102224822 183877804330651542 110132150889943622 280564823803365878) (.w4 202317456107314098 5419576660661958 70379579444762 163189853057123022)))) (.seq (.seq (.seq (.w4 198236721811758614 171493845958333098 139550615201977102 137152885156679534) (.w4 135609230958726958 47359769127096066 133630264645583478 134901639516983782)) (.seq (.w4 177686540266311366 254247665168879294 119144486704454114 66780966883494654) (.w4 106047903011638002 123641562247138054 172194140271479422 102389986727626470))) (.seq (.seq (.w4 342636236666112842 118576893871330370 173323502007822766 181484566905031934) (.w4 242846455405548586 103796820492881902 80442257229810818 99716099110800958)) (.seq (.w4 143522467653684810 120544598705769965 62278234985532858 117034678502893406) (.seq (.w4 177403514728811218 101833281917715175 123612409164534590 113504859850744746) (.w4 118160325020032838 105627163757841946 105914269527906106 39618129401808538)))))) (.seq (.seq (.seq (.seq (.w4 70392371544570 143482666337903422 117034678502230802 112663527057591598) (.w4 128284675538751050 143522467722496914 309553632667309897 127016049246937246)) (.seq (.w4 209209499925417174 106053078661142454 123639706788889534 194297906028677854) (.w4 143492373039615266 103797336112434746 118717356734615114 178106265947673638))) (.seq (.seq (.w4 242845716700007998 128742072152429490 212728486885270505 55100184989735446) (.w4 182476085764752458 117028635723369770 58760824219176194 61855734756740366)) (.seq (.w4 118300315155498658 120512967482479658 41025443976385894 375420744175919538) (.w4 117587964778845106 175154669970821103 35962334761650442 125471209939864818)))) (.seq (.seq (.seq (.w4 114773648763199410 89019508957454730 212729092483385066 173182549785383558) (.w4 95775436497292542 128143585643529862 52717646259098546 59746033859102670)) (.seq (.w4 101684641431882578 173323759675057674 34557833182875631 354873350254300314) (.w4 182472151681934314 68894460255210794 101966133584662074 173323759675057674))) (.seq (.seq (.w4 298998471195689254 117590219694218770 52709760813568946 58769358258375998) (.w4 95773800093226051 256080478192051179 182476025751864530 169518311203472650)) (.seq (.w4 178955982411076310 48063460872228538 117034678502888186 177403523284274434) (.seq (.w4 229898592561106190 116602106732416314 43428766105804770 122514004461029846) (.w4 72974644773457390 99863652869803198 66255945830042082 0))))))))
def a12 : List (Nat × Nat) := [(2529,46953237955601705410531707932774072782277597954065),(154,512569138804267024241997987845),(2511,47135925661624545201564764645417662498365383999492),(444,626470506440616737428240433290),(2090,1277592508549408117548837609476),(571,596749063763280866741135605806),(2510,328066599644564816578781758983240067645486),(2375,139195974983480357730126507564727234508674866404794378),(2260,19997410119112728371405),(914,596749063763280860693620326446),(1511,178861038968975087851465543022281318757657923679535110),(1296,1465229631233843919679205728438528563262733710783557255172),(2298,71939720280159467670331531),(1019,11249908931569719280157103105988388259677833873739377925373998),(470,16474559507133247102097120841689427499348650636814415931653641277415399326585977279075348822115074076)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168256806531827545 118715642854320558 68892793787976962 261138411956014650) (.w4 117595858820333882 63553488209479515 114781873640770350 74952924013727214)) (.seq (.w4 375420744175912118 117167530482537274 58761541542286374 261138411841982010) (.w4 117595858820333882 143483890283910114 177403523340110546 72978587614349395))) (.seq (.seq (.w4 222297579741580478 66221036347657658 317433428618051986 97464333610323950) (.w4 117589631282253378 166140607424925679 323488735692789202 375420860152611354)) (.seq (.w4 117589631226154238 305622370566899170 114772403266070078 42440631468759882) (.w4 117028506689932470 33850915849442342 63546049105439150 271310251712643410)))) (.seq (.seq (.seq (.w4 123640110777965161 260435802505027102 54966968018735790 63543553908736002) (.w4 305756022479194926 117590550271559138 119419381783407022 58761361075277058)) (.seq (.w4 19320600234888770 15273614628428842 172055258488054934 114498354498967150) (.w4 117167603444558254 128424751384169122 344176691126539186 100419146527999658))) (.seq (.seq (.w4 173187927020471970 49757523803608102 73964158056989650 230602298378751386) (.w4 45248779987782870 120550083354755226 117730377253979346 310258728746683886)) (.seq (.w4 202032437720844174 128143865035296058 119419330296228270 95775320512730154) (.seq (.w4 194291712714147462 344176691126932402 61856271559755434 98025483951868602) (.w4 181486276325090818 246613430811038386 127869231727182262 7395755562309746)))))) (.seq (.seq (.seq (.seq (.w4 58345414877318358 201606617432917530 120546828025528322 302805470334361250) (.w4 117735316514474010 224971811053047062 352623049307132714 202032214373902042)) (.seq (.w4 168256806493035590 117167603444552510 119277944197157930 194291712714147462) (.w4 344176691126932402 96618431183521450 109707936730909390 143492316977497762))) (.seq (.seq (.w4 127832553835139898 330107241678047498 40745064218696970 366135927086189810) (.w4 6545158686180722 50596894467629010 633329477289338 55663366714359810)) (.seq (.w4 171353748482885146 190211880466453262 14992135506562230 172479042689239726) (.w4 114632009569732350 97464286357556478 118293778175036734 59746128355985874)))) (.seq (.seq (.seq (.w4 132650548287441634 128143865035296058 344179457071846442 342346936219929902) (.w4 95777150247047994 120545255829445251 310265515071966650 238764978042242830)) (.seq (.w4 117034678512060586 58760824219176194 344177137858186818 143492316977628842) (.w4 132650543994835770 282077023018753054 168679044532213282 38492968176258254))) (.seq (.seq (.w4 294222398843070246 128145032969520610 109712601090167774 98026656434816682) (.w4 342347550525295490 119276814663624246 80434934280425034 181624909265309250)) (.seq (.w4 375422685578073126 118715642854445882 178142120330730230 57073009449048001) (.seq (.w4 116465513838618286 80862695773638178 297454911600397526 118717360841231066) (.w4 59746300147076418 319405050695321246 18651718065784174 166990117671998406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58055448750129846 168259516419080202 104256708426666958 104190042920263977) (.w4 119567802980444498 58063330127454470 71599272427530 375422385152138382)) (.seq (.w4 175720231227427782 59745454122011858 319405050810664606 177403604930597838) (.w4 209596486371316474 209667167246811390 1905571763126969 11191308237475058))) (.seq (.seq (.w4 59604149614480622 87714699014382098 259875708694235626 191614148397307154) (.w4 242843195476746038 59604149614480706 48916024672068114 2327582485315686)) (.seq (.w4 28472737631906222 16256028181595522 116462996890916114 267900919623654666) (.w4 281123135159599862 2328566029027234 306879912333085138 18652933490418550)))) (.seq (.seq (.seq (.w4 169941687570999726 366274727372198618 348398180223062751 330391323523096970) (.w4 127302244506077078 97748415620516090 173323502135217522 111255683997306158)) (.seq (.w4 115480471751429062 306879912333084850 178104784312272078 270854749089106822) (.w4 178388355028421522 130123166134506234 169986879378755214 117308486867036169))) (.seq (.seq (.w4 297454632529104242 117027192422993222 111254794928983342 306879912333085638) (.w4 319405050695324510 309552215318399878 308852419050670994 130820930873789710)) (.seq (.w4 278559861415154610 204141142073871574 58197934289911822 288171314021729902) (.seq (.w4 319405050635422974 35536325490574702 24560094061305583 115619426828884946) (.w4 278593507065140646 309552215194931934 59465112961354642 59604149630862998)))))) (.seq (.seq (.seq (.seq (.w4 175714342819275282 48911729961935434 99715678204006022 104262472316817038) (.w4 23577109262440105 189789612140993490 124201879300282742 126036951660301906)) (.seq (.w4 314903688609074790 115478753585858134 118013982574578130 18508472517330126) (.w4 178675688251009454 177403574789279366 124201299697772691 228631578261654766))) (.seq (.seq (.w4 119566033609758398 130118287289297042 106049092756384174 115480471751431250) (.w4 306879912333084850 74369602888566 262555231310781714 24136992667407318)) (.seq (.w4 262405053534897238 104224281302730234 178394191906016526 39101015208300166) (.w4 121110812999492337 35542046429875414 309552112102474838 99715691167554850)))) (.seq (.seq (.seq (.w4 131102422909520774 118717485583634054 59604149630866374 308853780571955730) (.w4 215683891452291242 111254794928986834 366274637112215202 11333016701928535)) (.seq (.w4 288730484458723842 309274390918792326 21044281064099374 118434038983497238) (.w4 81001011089316346 39058641009052378 351850176118986 40180804201153798))) (.seq (.seq (.w4 355299638405825658 177405047983251754 70300177227387710 306879912333085638) (.w4 308854003971591438 166715011799519994 288769319542133386 179972077082185333)) (.seq (.w4 15273859562671557 117310003312132522 117029924064789590 174446262207841946) (.seq (.w4 59746459146059878 237037461922186910 221461512695253382 148549512149281182) (.w4 150383407368441994 147427147017294018 146301285764108522 142971146))))))))
def a13 : List (Nat × Nat) := [(1265,72845344697666120689647662),(2122,3579024160511758573573),(1489,1538887547763812467410220425222063982318288907),(740,328068593506853285072440281679116073140288),(277,4315538601718435298429237821309026429913481232),(2051,12103594766085547443945865123885170931872548684635243641430021),(1278,691493817019077774808977651148882484723770),(80,19435458038602136558811822542268462985799124709544436420698123),(1090,1254377702534376928533346847827044467847640996763922002243466267688778349854603308989442807314034108989487)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 145034687029776429 143768083985928494 142501493834060114 140953428705350010) (.w4 307445911788261798 139123914369470918 137857319922897390 136872191862968850)) (.seq (.w4 283520684793074230 135324126734263842 347414602582135366 134338573494328242) (.w4 203441350249744170 215827769606870674 151366881816414462 106047684008678322))) (.seq (.seq (.w4 75366782643144354 59183375972894866 60167116744623758 59322666053998510) (.w4 165441957859497054 366272068820472934 39477331823465059 2328566029423202)) (.seq (.w4 170930578126738354 375417819403326270 78323936454058618 163757432933123746) (.w4 3590126826095978 123185485292307522 15413600513624494 119558293910260926)))) (.seq (.seq (.seq (.w4 288160074213042186 233979787413357666 130679755248574766 133352852708065602) (.w4 38356147612881618 309560371425771622 117024542538797982 117588316944538358)) (.seq (.w4 375417819430199882 178389523332531562 179938331447071582 59604149635713938) (.w4 132972919941308946 242846593034555001 59604149635716018 132972919873151506))) (.seq (.seq (.w4 312510064721857885 50324821260835294 58055758232496418 492591946859822) (.w4 257198994810012790 177405047983251754 262275766392787706 35537704065503918)) (.seq (.w4 2892585429412131 79403379264974 121250652932476118 241582601226756786) (.seq (.w4 370495451932068994 177404674437487902 70300185817582846 174453482048128674) (.w4 308852019689491726 35537704365523474 24534815262180842 250592592078374170)))))) (.seq (.seq (.seq (.seq (.w4 219630387662621910 59322666073001090 178675688251007506 119566521928100010) (.w4 97748772319989030 306879912333085638 366270939122963330 250583121675592827)) (.seq (.w4 121674179412034238 3589976374453370 375422702689133150 45987462689919922) (.w4 334467792908786657 38633898849934730 24141639656349778 311391187287608870))) (.seq (.seq (.w4 117309990199036150 241582601349434742 370492840524713090 115478732109452210) (.w4 174453482047866522 308852019689491726 48776996557755130 311920766483760114)) (.seq (.w4 268184730877362238 312511297411550422 3732981787727970 131247236399043542) (.w4 375418738517813538 178106815699557110 174453482047866522 366272494155666306)))) (.seq (.seq (.seq (.w4 25121708417650371 18512393561375042 40743744507193774 123219126370369714) (.w4 374861058425556574 116604975732164650 57078661858397706 203299109529131538)) (.seq (.w4 97744657634371258 65094732754652546 59604149630863310 213289499757185394) (.w4 306879903742888590 308852019696702338 17388623075715242 243265468062564490))) (.seq (.seq (.w4 25122846680350782 39058641123216546 115478732109448398 375417815021589598) (.w4 178674254016872550 13581423183462558 57915020521439710 48203249283563526)) (.seq (.w4 53838568497938434 179938322982699018 306879912333085786 117595596936516530) (.seq (.w4 301534047022590122 59746459143700718 8420242867422878 112802834277797541) (.w4 115622351523220610 24138246863266442 309552112083337694 48914289709352142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115478753585861590 48211202443412466 258648211227476582 14992337341320705) (.w4 280841724865348018 265649901520233054 173884695253814822 219630387666291974)) (.seq (.w4 213150939866012370 59465211744031666 59746300130166422 117591495418644126) (.w4 118013974056342402 366280770287116874 309560972710549419 178667734212745938))) (.seq (.seq (.w4 35542720659918498 117589352067956974 177407015387599710 306879903742890950) (.w4 114776697144453290 232860690870242762 3730228606082446 70302019874524318)) (.seq (.w4 59604149599405994 306879920923282150 166849379879560054 11902816923753766) (.w4 168397539781443586 50174650860153002 24280740873182098 16819549345482354)))) (.seq (.seq (.seq (.w4 371867686320406534 34273367995812222 131108427348387594 371902770045096882) (.w4 22451686097880058 127308102847760010 59746300082455234 48911729950262942)) (.seq (.w4 118294998130427086 298719015019816498 375422685766422150 130921735004689330) (.w4 319407378451993722 130959662617755887 35817946390005138 115343054059408998))) (.seq (.seq (.w4 34695284856397654 269023263404133598 48202600794883698 71788250989534) (.w4 168256806588062858 119419381783407022 59745170591910354 103656770379515550)) (.seq (.w4 48911725466560050 319407722034828230 177403604955113810 2329166154279082) (.seq (.w4 290704013289393330 129693442009012698 57078661626004482 72011623241618) (.w4 117031392986595338 70300185817582914 175712573185918982 48911725491588386)))))) (.seq (.seq (.seq (.seq (.w4 18510950713459918 177403596410397278 50180492193278382 58476939682711122) (.w4 2040738679029766 207763780642868546 170089639752335630 289567384491721990)) (.seq (.w4 122793761399053222 62424182325191298 119415821371510218 48911725434963770) (.w4 3600262795560142 130958030449480646 59604149630871598 309553272018641426))) (.seq (.seq (.w4 366274727372854230 229333500608544827 124204323461988418 129696701813565770) (.w4 116602110794862078 130958030556954682 24843862632638510 59322666074440394)) (.seq (.w4 59745269371307982 344035953691657886 342347524744877130 60027534684523410) (.seq (.w4 131106718117070502 3600262795562610 178108743995564638 213193288303840902) (.w4 114359940266664837 232859045814668746 115056742994479438 23577087713543162))))) (.seq (.seq (.seq (.w4 351845890987322 115478680710225170 59604149599406030 213289499757185394) (.w4 175712564595722894 48911725491588386 130815605297578510 256327916690150322)) (.seq (.w4 264945694467755230 118299224140219362 375417815141256818 351640028875696298) (.w4 124204323210330178 129696701813557582 36100258939473406 24142313987968242))) (.seq (.seq (.w4 264662076007448582 117032986333217854 59745269338016978 60167116744623774) (.w4 59322666053998510 131100580486652434 18510950461543378 178675688251009454)) (.seq (.w4 320013041965534854 289296556792684905 360358405614407166 121114098496774210) (.seq (.w4 309552215357727622 175714278581928574 182758127773486370 104226557744452686) (.w4 59885633190171450 20947474 0 0))))))))
def a14 : List (Nat × Nat) := [(1837,3488851782436742214121408453492741),(740,40047435730817051400354279637174419520),(944,3958556518414998005141104295114292329388818438),(2642,958227857466147902404060160169),(2498,4315515461520279709181374323759753349504172093),(59,5664733687725264279854231252210545143998644288),(1716,5395462653527979823775487182880779),(159,6653977781274935722635539348676347805980149338733282411684076949151801350)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 178104784181199485 177409351622001870 24844050439841962 21604675707805526) (.w4 121104610999208666 266636288088147594 118715642849727154 59604149630864706)) (.seq (.w4 319406893176005138 178114748356039602 50180492193278122 171493759947578694) (.w4 40743505265755586 122801453795452958 232150135738797342 280422656250809266))) (.seq (.seq (.w4 65094612496223534 102669816729504710 178671689688090258 35545963278304622) (.w4 250584453420582335 39197175324154154 774066962111778 24700170088415250)) (.seq (.w4 115625345026556602 96197640425113022 121107664657124058 3597080478158282) (.w4 35536776501469790 178667734008529534 319407722116617170 117028510984907182)))) (.seq (.seq (.seq (.w4 96621721144593730 118295221284832930 342347524894952322 60027534684523410) (.w4 22493991702955686 316311239782370821 361916916101481434 221313203053861470)) (.seq (.w4 174172651522296402 105065901832080454 173323501971773366 111254971054755118) (.w4 59604149630863134 59183375976695490 103658522726172302 71431756255862))) (.seq (.seq (.w4 633544340088690 118294998130427186 80997407511745490 15136806067873962) (.w4 633544338252574 178530643146507570 349387568970629331 70300361911109274)) (.seq (.w4 182749447603685150 60027534684530178 34738153189869222 131944034597408173) (.seq (.w4 90285343237147234 316308551020908126 228913512719388122 59745930862725374) (.w4 173187927038559902 306879920923282150 269023263084319350 355291791545410370)))))) (.seq (.seq (.seq (.seq (.w4 117028360606388910 375422698674261282 114777362980513962 120126561245531314) (.w4 117729964990079774 121671250497181678 177411061175359850 72270807055535314)) (.seq (.w4 344036400260122274 173187927099511882 306879920923282150 355291791511589494) (.w4 228955886991119026 322084496099448809 323629352924679358 312230140274615202))) (.seq (.seq (.w4 177407015282481514 111254971054755026 65937332268762910 59041182461396674) (.w4 344036400368263698 186551394687625386 16825296209124242 13722646046639730)) (.seq (.w4 267761079562862598 48911729830726866 126282405520015462 234828077997304018) (.w4 13863155874070862 492587657658706 267893862772834306 169237995839757010)))) (.seq (.seq (.seq (.w4 361917014885733558 237498014254041598 284366849258621374 207385371477611350) (.w4 119421172758812654 88455497941191890 60870920135576666 60308515633694354)) (.seq (.w4 342347524684711598 59885633190171450 3589370786812882 176138333445883086) (.w4 59746300155729846 118714543467202206 178675688249828914 317688379281320366))) (.seq (.seq (.w4 24841908422387758 73544209136553202 58061380297231866 352262502811130) (.w4 59183758298389946 106047507859834510 175712573185918982 117451015512722722)) (.seq (.w4 53870256872423950 128849012517969701 116461317657267742 306603617044202178) (.seq (.w4 267893862771523598 169237995839757010 2330851099346426 93947687509626110) (.w4 98169683403933610 48911725425264298 309552215508845070 43282213116778858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 22454430578313470 59604149629167154 371590837321409042 124623048115291786) (.w4 90012668587740610 237495613365623922 221313465178196414 215545792212705170)) (.seq (.w4 176141649068630318 177406405351510918 93945797608410366 69035133292316474) (.w4 59604149630863134 306879895152690882 228918971910917410 113791711962139538))) (.seq (.seq (.w4 366269998567459546 1485116183453591 13589991636800498 35828910590885990) (.w4 86485791606771310 361627830455307942 77367501849550 73544209027112382)) (.seq (.w4 296470685491202566 130675816763555906 242846107497865110 59465112962012082) (.w4 59745269360035478 344036400368256670 342347524744877130 59885633190171450)))) (.seq (.seq (.seq (.w4 375417815021593106 22454615445274726 43282213116775314 289295348991240362) (.w4 178667008155517362 280534442225762406 110554599338091626 118714792636127214)) (.seq (.w4 59746300168309358 59183375976695454 103658522726172302 120973882077547650) (.w4 267893811503893718 233142165794524350 296470685661597014 117028635480358978))) (.seq (.seq (.w4 59604149599405994 182893943453191458 60027534684530178 18508472505665190) (.w4 178675688251009454 234866861385651142 116604773748123325 360358405775229062)) (.seq (.w4 119838738022998082 3590298619423150 366272837755012302 125893186204638655) (.seq (.w4 2190259379178738 25122846680360962 48911691359391086 115484598966091878) (.w4 100142897630783658 59746459197183982 115484599211591326 228918971855478814)))))) (.seq (.seq (.seq (.seq (.w4 175714364298035838 173182914799412786 245520355069372586 121678556235107850) (.w4 284510322709961234 115480523351459022 175712573185918982 342349522054745378)) (.seq (.w4 59885633190171450 22454615445283346 366274766071597970 8947149284089751) (.w4 124485811065397482 174165697822005226 43705568082862146 131804637238723586))) (.seq (.seq (.w4 309552215424180906 375422702694373738 178106815699557110 59745020268054330) (.w4 59464490279175838 344036400490415766 228955886855326610 129834085004152469)) (.seq (.w4 237497258300483630 87750925689100266 176136817320992658 81001543649922346) (.w4 93945797609065774 64108032709691194 59041182455499718 98169683403934986)))) (.seq (.seq (.seq (.w4 112664364541216426 173745744743303654 130259123308531150 306879912333085786) (.w4 253509730949211698 49610520034640898 80718891894112606 126178273229343922)) (.seq (.w4 166567913687031698 15273610336864262 100138517794590354 59604149635717102) (.w4 166609179615502866 43426438184772189 2463672804639746 208756502386246066))) (.seq (.seq (.w4 5146867878272170 310684634827263594 80715782217207334 344605749998720870) (.w4 311389314523138566 25121716847579774 124347899709170310 372186865801038622)) (.seq (.w4 131523157965212134 173329673948040850 115480523227991294 69035133297431494) (.seq (.w4 60870782687971334 59041182498359158 60167116744624250 59322666053998510) (.w4 344035953638188706 342347524744877130 6986999335826 0))))))))
def a15 : List (Nat × Nat) := [(159,40047172057014812397645584307288244288),(52,5679374302552088056222729340395525),(246,328068427353353811957993129765168590495882),(2106,47688853593688009516289727228673237003),(2198,2920907171706133463023089774370827),(2330,2821372338866066377468052698421343876866342976),(1903,11551203687879180446877162790253266514872035632131839059263499),(2055,11551203687879180446896221261256830638657730417762139378147339),(2020,2576059160072326515345363191341061),(1774,13154931002094405422853154497309876198371561185284),(1626,348737951412427953433194916889326239401914580368621626)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59885633190173033 228955886855332370 259038640943465369 116324668915916070) (.w4 3597079478506450 117024250556785246 370109862480511986 235110587877625269)) (.seq (.w4 74171957839194 168400541963585162 118715642858246830 59604149630864706) (.w4 97753642505150994 58907023945607338 347132818335796498 106049092984448478))) (.seq (.seq (.w4 59183375936587426 112662831467923086 55240200015947946 24846315046116770) (.w4 45257696158095966 114641677440319490 64107912475775922 59181971482281634)) (.seq (.w4 18367326995416718 366271785289460142 255649649793214463 40747559504649494) (.w4 341081106336515722 59746300175919150 178526588743779998 43279249468494806)))) (.seq (.seq (.seq (.w4 282678161656096938 277612841430749838 24136485696767134 347132783885358686) (.w4 123365279882743234 235111421081495550 96618096140027086 182750792036452358)) (.seq (.w4 178526064505066574 117456727694578646 60027534684530178 375422664104281766) (.w4 69035288036319130 97748703439557510 306879912333085638 366279812602857726))) (.seq (.seq (.w4 59604149739654610 173187927038568726 306879920923282150 375422664314522914) (.w4 24844063522793642 21604675685785430 355293586796908198 177404738862128538)) (.seq (.w4 108160404191382782 18375607461545618 248307108214548910 51869811318260602) (.seq (.w4 361351346110141098 58899882393541910 211468485230005678 59183414643330370) (.w4 59464490279175822 178526588743779990 43279249468494806 33573975418972330)))))) (.seq (.seq (.seq (.seq (.w4 245095072678215686 127725659469452894 74100256967433494 124767805722010334) (.w4 113789242265508378 60870782687971130 347975241752446838 178526064505066574)) (.seq (.w4 342347524919199086 59885633190171450 177410103229620754 309524097423190446) (.w4 375420907601994026 120373913626284978 48209043212927682 58898641137369702))) (.seq (.seq (.w4 168400541910902642 118715642858246830 59041182499540290 366280770287116818) (.w4 341784493224404851 117308362524532762 119419381873312258 93944083861277906)) (.seq (.w4 102669816729504710 116321335919578078 112661852095972338 44413875855392870) (.w4 39197175276968914 775325607337250 24559445484961810 242423852297552558)))) (.seq (.seq (.seq (.w4 355301236136943682 218924118947206022 43284953232771578 59746459086032194) (.w4 59464490279175838 103658522764445334 370070718297867250 98169683403934986)) (.seq (.w4 118299224194614954 228916699902453298 177407015203834770 355338151398411394) (.w4 320955546874225245 48911729697564530 173187927038568726 306879920923282150))) (.seq (.seq (.w4 235113431443246370 178106471957862762 355338151542725366 121678551922582109) (.w4 48913452277239458 177407015387599830 59322666053998510 59885633190176418)) (.seq (.w4 104226609284850194 178110277311070846 170650364906678442 58201284603747514) (.seq (.w4 199073192322466942 166708646797319318 270995181609063963 211117005931678) (.w4 177963264864879282 35539740118684602 3314445707154107 37512542885186718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168682695214301866 118576704827364890 222864931834765210 69035262169517310) (.w4 59604149599407046 182893943453191458 98169683403934986 116328899357640362)) (.seq (.w4 112671816270808050 222904175000358554 284677783229635137 114771892260638117) (.w4 117305720898129494 113504790890618218 179096084209402542 96618431201088438))) (.seq (.seq (.w4 375420950325559818 201858162013834702 58202890949690590 290974823747097798) (.w4 119139663504679518 284645364895521102 21604675751715474 25127721197699226)) (.seq (.w4 131522621196930422 35536776521911954 103656744344820074 104226609493511458) (.w4 118715642854320558 178106935958641398 98166217102134362 366278678676702890)))) (.seq (.seq (.seq (.w4 301815072420957075 48063461083520530 119278592805634578 81561310110651342) (.w4 116606801086712246 119137773731778082 193028176273410298 42441516054025802)) (.seq (.w4 48911721300689878 319405050635953158 309552670590963314 219938642000810966) (.w4 203444708876953065 119137812326982230 173179221208536670 119423169946129214))) (.seq (.seq (.w4 106047842867676842 59182126101104290 319405050570409614 375417815146501214) (.w4 62420123530756198 306711610927943114 116460750621442754 285633392070302150)) (.seq (.w4 309271732437321750 219906115927475950 65094659735620314 65938749634709454) (.seq (.w4 308852388948018834 59745454063690362 55388192454543006 58054881828864690) (.w4 178530948099145738 370358713156829710 59322666053999934 324480026871800338)))))) (.seq (.seq (.seq (.seq (.w4 177407015135022398 375422685635349774 2192216821049514 18507467310301898) (.w4 262553775601811458 375420838878325022 95073608891305214 178675606698526362)) (.seq (.w4 43279958203638790 370397062796747638 67768890983912689 36103012177087666) (.w4 42010142668426482 262553620934105998 119427215851459250 319405222489822158))) (.seq (.seq (.w4 265119657606718470 24849991488835105 24139969129811362 218104988631470) (.w4 338407136893672262 34551257739493442 48909848630070454 177403244358869878)) (.seq (.w4 178675688264897614 81700905107958190 69456065856473530 88455498059814146) (.seq (.w4 59604149591804470 306879895152690882 82544887397984426 69878836705691938) (.w4 130123264918225874 69916761265343946 264656883526735173 69882281329099322))))) (.seq (.seq (.seq (.w4 56929845317536610 1618805440190630 242853993231745034 59604149614479310) (.w4 306879895152691346 115621299433184874 268878973701525026 178529144265706818)) (.seq (.w4 177409351540478926 52858361409284266 90990744289219274 114632752360005702) (.w4 115052929134036674 260724402734956546 178530947957329218 43280417956234606))) (.seq (.seq (.w4 3589370847241078 72272671214608990 232151939558344346 65102545212739106) (.w4 124210198705276578 115099258864604082 36103011969474629 72270510654557426)) (.seq (.w4 96160958074783394 175856867015462086 260722031998998950 338407081117157254) (.seq (.w4 375420233289507422 96618096140029182 59182164761708550 178671689799239310) (.w4 119284923594114414 265124863117167506 0 0))))))))
def a16 : List (Nat × Nat) := [(2629,279054472634225318785685444795204580515869),(1903,1410059043930564019394184910919588197616215287125468635164),(1414,11602052036812193020283691719698607844769606639621),(1198,163145419626744424729943121244223107761540899083993092),(2022,85737173310047276827389541602067357710),(740,4888570807741065876418785757331520),(2631,2687537918008142111313430787515318868145340474),(1883,306876884746309214952383260245078651384942561605828238635562669880290696808193664469434126609313650180154)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101123529854885229 319405050580371106 118295221394545398 342349522054744962) (.w4 60027534684530974 265125421627541158 2189628068407101 3175709844374030)) (.seq (.w4 265082755160015970 375428552714685730 48911729890626814 104219750414095302) (.w4 370391299082880206 52989431796279693 324481581945783234 117028635723375478))) (.seq (.seq (.w4 324508644309668806 124063873758072257 74104947083094303 116602111106423290) (.w4 231729770224624374 47924668902474710 40462687180100794 257205334161555458)) (.seq (.w4 168256806501686402 70302019878463918 178530947905291938 374995044219159918) (.w4 299005058646379790 180112440866702810 119423337386018385 48911729830726866)))) (.seq (.seq (.seq (.w4 123499764035135507 374855350572492874 116602102286985502 375421036317583378) (.w4 59182469713171378 370776865587693198 360924787404112890 314057966686771438)) (.seq (.w4 173182893299407354 64108071342640338 183453117865068370 57914213060775046) (.w4 3589371090501638 309560925352952422 97752830850565458 81000628829752614))) (.seq (.seq (.w4 59746300352335150 263393798068569758 306879903742888590 312197139039332782) (.w4 374820437678818522 120690159530609906 203298950797266286 34411370530408050)) (.seq (.w4 20762307871440906 18649184130761850 117595597071129742 59746300175913906) (.seq (.w4 166705047743825566 168256806488314506 256775549671904206 43745352325081518) (.w4 125893521236233713 314906802535335926 312227911285152830 363602231202614450)))))) (.seq (.seq (.seq (.seq (.w4 114491001230923494 119419330300029358 306879912333084678 168399979032284478) (.w4 11897761793774546 366270990671611018 8095908140844171 287321065256981654)) (.seq (.w4 36108694427206826 115476429943544894 299741109862079374 58761880707861969) (.w4 115482520267596102 41728989610835982 257058441968027250 179692036744088866))) (.seq (.seq (.w4 299701583389991593 115476429943544894 15838106525045366 178533340146631942) (.w4 127579038193590599 36105619184489606 312230135881597018 299702270361280830)) (.seq (.w4 58055762320364530 493322100999330 257058442011148298 205972924298370342) (.seq (.w4 43709489500726946 248190562876851462 166286477282057346 177407015199254958) (.w4 59604149626277186 98166199921740802 95074682462733994 104225475358557850))))) (.seq (.seq (.seq (.w4 324471772070613966 366274748833400014 117307172691150043 54537153554353446) (.w4 169804957441656454 292241667552518826 118713125844359542 183175426810518262)) (.seq (.w4 270886157938786918 228738777356112893 290556073138392198 48911691187824658) (.w4 191227172174103054 18507746372429629 221459171808019983 89023954162616346))) (.seq (.seq (.w4 120123133633693590 245562910571957614 312226884569999165 116602110794865474) (.w4 16818866499294522 242847709689610246 117594437236626526 43282230418539022)) (.seq (.w4 117028656956117966 362017840558445490 250868329264777270 131670277733681942) (.seq (.w4 58767039052713426 310965315345516162 310537270455768722 308856456496223314) (.w4 117028510980967694 88455656932711158 59745454023445446 106893131091871390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85077613504695298 213289693030581938 306879903742888590 324475723371318590) (.w4 309552670533289166 375422685635347674 90291969213442218 59745269327791770)) (.seq (.w4 211461900037883550 211461955861188102 360927123789647486 59041182499542622) (.w4 59322666053998510 233810511258781038 122382685850378158 35819879189384698))) (.seq (.seq (.w4 59604149599407346 59041182461396818 339398046156360075 57916098723391506) (.w4 212899397042862 262414575530344878 114349499207324922 71028235247730)) (.seq (.w4 114491001528844354 59183414603091198 59464490279175822 324471772001404566) (.w4 309552215508845070 205979933681059034 59604149626277186 242847971545777358)))) (.seq (.seq (.seq (.w4 344036400368260018 173185745404630094 306879920923282150 211461878711036074) (.w4 211461955685289398 108156830700342910 95074682461947538 98175017489729178)) (.seq (.w4 366278678676702890 16819815877476623 119417500814869982 48911721240796402) (.w4 261005383947427107 262406814417749110 201466004614749322 178388406582713586))) (.seq (.seq (.w4 118291351630189522 31737872369821234 119032362217702534 124626488435084285) (.w4 237777702529600822 34419024271578698 123930660771801502 177411061012696498)) (.seq (.w4 65939084721197882 59183414635333494 59464490279175822 51862896293906070) (.seq (.w4 370397062740117018 325317558422546045 129558713120786542 314057966597511406) (.w4 116602110794869022 65093955420225806 81981405941270302 60167116744624250)))))) (.seq (.seq (.seq (.seq (.w4 59322666053998510 18510503779699602 43708436918249902 175721373684143062) (.w4 270859744018114098 59885633190171450 324472751494210066 124449627311506970)) (.seq (.w4 123321515276829658 114358080749773534 261001230568988646 261850015107718158) (.w4 71590700975394 59322665974303002 104218315652532026 324471772070613966))) (.seq (.seq (.w4 205974766709711454 59604149626277186 242847971545777358 344036400368260018) (.w4 173185745404630094 306879920923282150 192425834187139126 277612407637737754)) (.seq (.w4 171347898552494498 132934565957535342 211468970551610710 120404625808887150) (.seq (.w4 177407560686444610 72270807017393474 59183414591293090 178671689799239310) (.w4 3600262795560302 59885633190176418 268567542691602962 120120651100391018))))) (.seq (.seq (.seq (.w4 312234293655971746 81989076856800258 242846107583719854 72270807017395122) (.w4 60027534578747042 59464490279175846 48909457912563350 3592330014041094)) (.seq (.w4 178108744015356510 270859795497554818 299386325337188406 312226407860215874) (.w4 118300912137340550 43708437167154738 115480523227998638 178104784181201810))) (.seq (.seq (.w4 493325353067526 365569154349474442 312229766500131506 54966967835238410) (.w4 261701362032509982 375420838878322762 95071697513681842 119284386612577946)) (.seq (.w4 48911729830728654 104217443763819462 55241230730111146 119423883141914254) (.seq (.w4 35537708477125582 320398028980979170 24849750914310530 341784884064886990) (.w4 312229917011807418 196972190 0 0))))))))
def a17 : List (Nat × Nat) := [(2305,40047172057014812397645584307287875648),(1279,517250467943934560436824491317289986621444),(2564,4259853442870314821695455142504426009994280974),(307,783696160526819392),(2129,26516819642393482145277724918762456004835944624731030940778501),(1204,517250467943934560133965829095230231912452),(387,5753897175491277490425386309250582152889851908),(1444,4315507292583498395917668792331230632622563358),(1358,686050130362077893535690992678219593089054),(610,1304278756374475036134966704555685739733001249187366873762477528825880),(16,686050130362077893535690983671020338348060),(1864,4259616578595242574426140888651291116018417678),(845,930969599781064653717727780889),(310,40047172057014811659622692921039913018),(1871,40047435730817051400354279637174050880),(2066,174245675893517250990189139374422140346415),(1502,698780463272153497279573993849169199720215168875886952559484619360410902352081307454532045256977904931461334953610754272490500096006)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 290835808594892665 347977050048899350 33855404301166082 43278111289704970) (.w4 375422694225290246 242846159071023930 65096523753001906 108158578775361310)) (.seq (.w4 60027534578222738 59464490279175846 366272494153827990 48767148352906247) (.w4 35818195468222994 118434558677032414 122940782756047142 14566791866682882))) (.seq (.seq (.w4 180927299189670322 168256806504829970 59183685280142138 59604149630862990) (.w4 118013982641038542 42443809596574902 325460520795023659 257064923289159130)) (.seq (.w4 46233718819594458 70375222477938 112802237452848790 97748772319989030) (.w4 59604149630864638 117591585635901970 34560478806872962 348864226952685998)))) (.seq (.seq (.seq (.w4 274376068107541893 2463372230730158 370783558261473994 375420744175912118) (.w4 331510794091564286 308852019635360690 23018462030178474 21612930701399790)) (.seq (.w4 119424046008959130 226488107230888650 87753674590849050 89018546699961346) (.w4 90294524707311222 329681455682750710 54544394877871150 131241330805245190))) (.seq (.seq (.w4 25127055593508470 217795112943069614 299146823771957126 119427185630060986) (.w4 59604149614480594 124345546262908562 374478728990102450 43421365663766821)) (.seq (.w4 258329963089431830 233978159710282374 375421225525382606 131239913439430606) (.seq (.w4 118011972596344014 115484534664929914 306879912333084850 188807287679592618) (.w4 52999065513169586 117595596859704258 331510798209722798 203299151581385650)))))) (.seq (.seq (.seq (.seq (.w4 245804953448811894 114491001231049030 166849379999230382 2894843401699666) (.w4 349384515073934026 5418743457317850 117034678703816706 70300185817582802)) (.seq (.w4 177409720922867362 182893943453193090 98169683403934986 366278678676702890) (.w4 64252034380366151 346576474228070322 114771883580263846 193023078312254254))) (.seq (.seq (.w4 39619280337969434 69035360952189982 67204162949155514 347983556809000594) (.w4 182898865261841698 59885633190176258 131239003173618646 100419692154000306)) (.seq (.w4 119284386612840098 80997407509254970 9225453567846570 207763999806661278) (.w4 1338181100444318 43137653116148383 346569554841770654 9222156114790442)))) (.seq (.seq (.seq (.w4 117029159359807870 59745269336837422 118295221538064030 117451015512729138) (.w4 60027534684530178 308848768521406118 375418304767528594 293798952712906922)) (.seq (.w4 25121716847583334 375418304666602870 11480604458683646 177403609416535670) (.w4 72033317193643 36100491092099498 349384515073934026 11472212098221018))) (.seq (.seq (.w4 115478680810491510 59745209198249626 331511158989063838 182758127787119538) (.w4 98169683372746242 366278678676702890 23295522801353031 43142747017907662)) (.seq (.w4 257487097126261794 119419330291503794 52988749153766610 169243536601417643) (.seq (.w4 242142548893968762 18367275219361930 118293443123545074 331516579447121410) (.w4 119284923550469766 60026525297347474 306879912333215394 242846107583719854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 366274748837073842 90989270942124947 341502880721872402 232993620053003246) (.w4 60307845586554094 496011015556642 115618314232859326 356136783404010426)) (.seq (.w4 183034693799053998 109290513295152002 323910256562866086 117028510980967694) (.w4 178388410996297006 131100138098070482 298719014911412954 178108744098194294))) (.seq (.seq (.w4 177403574866225582 90998014633027754 113645635784347134 230602371473409426) (.w4 56933556066913494 352361318516310 40463258579566606 173185328792673626)) (.seq (.w4 166990117367911374 121106505048855214 21614661305180458 132648727300472834) (.w4 178106815574643670 259839056573703030 119421653974188598 19950825423701358)))) (.seq (.seq (.seq (.w4 11190603969403821 126032334248676542 42161965399743230 45249570014430266) (.w4 118720126638948690 43278270281620214 328692973194906834 117026389216011018)) (.seq (.w4 298719014944575118 178108744098194294 8489066376538542 337840583505020366) (.w4 42154307415770246 114781865291484578 71575000881366878 129691685079418862))) (.seq (.seq (.w4 116602110794862078 104503871022768906 343753138615683078 242846159123320098) (.w4 43282221745638722 103799032450845906 298719014944575118 104221562711647094)) (.seq (.w4 177403575118795718 129664044026372846 115334876448234150 98032867089122978) (.seq (.w4 194017075313446434 114782032774760238 220470560576838706 114491843161952906) (.w4 126032334293900674 132654830481378674 75782900093910 46513750650193186)))))) (.seq (.seq (.seq (.seq (.w4 108440439393328682 175712989966050858 129689821347909026 57078661737417970) (.w4 116461317558704806 8797641653689822 45530052858283158 62698561800306702)) (.seq (.w4 46796638699063194 271701832433075498 118715642986964106 48911725535628610) (.w4 168397539558098126 298719014911412954 178108744098194294 177403574866225582))) (.seq (.seq (.w4 116188753739227886 496517776346074 257206768700949454 168256763473635758) (.w4 8836691319131786 16537387227485777 290696059015076318 8807180597659546)) (.seq (.w4 108158965385332378 59754108422916942 328695589091214994 118290428367545898) (.seq (.w4 220468799640507198 181766462834807434 118722712379528266 319412846003292890) (.w4 178106472103349946 366272481148348846 34269834085180543 114773253737221214))))) (.seq (.seq (.seq (.w4 62708522172350810 96056666549979034 342486097438641662 328700695735770674) (.w4 119558294126400558 118717360786580234 131100138098201554 298719014911412954)) (.seq (.w4 178108744098194294 177403574866225582 12851928691450606 337840360282849678) (.w4 40745244530247290 263957155926966274 3733291147272662 65803488254166018))) (.seq (.seq (.w4 232859393696014978 59182126110805070 119421043936929370 115476429943542734) (.w4 130114975820354222 232889149472312094 117025135157651389 366271390154688230)) (.seq (.w4 119422865177225151 319409182406937750 357975287130425062 97746156475720878) (.seq (.w4 59183066973116891 69596837688051370 239465796476143666 46943561123961974) (.w4 34867714904097758 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1467,1605827899970098373538948247895172936154357765),(1703,699643477722535041450511816217791960399886),(740,596749366179329330617527558208),(2235,2687537918008142111313430787465777622976823354),(141,17678059569411709892255618541672909389095315141699563136720901),(2242,2687520223158807291179111031636435835218771997),(2543,2821341028402185460146442698558691367638409355),(1654,104090266839202385550282189862827324617847123782460455660361736220),(247,288383268365313303049135471339794296263326085386303076180842578518839638195286768721041768395598983299077)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127297816311569621 232851972049676334 357975287100670058 100136799889205130) (.w4 130121409677823434 48911725480054014 97746186521481906 319412846003291878)) (.seq (.w4 375422685635350202 57043469726192562 297448692487751282 257203345906009210) (.w4 173181068168071954 178388410879120190 103799350246576814 248305192659127002))) (.seq (.seq (.w4 3740755462920910 116324986752928978 367406494200539339 296894336939527626) (.w4 16959294942021810 59744066719122590 211121265508362 58196731752949290)) (.seq (.w4 263673426153113198 48909921709399450 121106505065366734 116324948229431594) (.w4 259038804160349170 168397539616691154 104322933646364346 257347506261789910)))) (.seq (.seq (.seq (.w4 178670289640035278 9649161869369167 117024250474726574 132650217563689602) (.w4 16540611883013078 33569183260549698 128996488827964490 343331609027479926)) (.seq (.w4 109707756590406638 59746188498766746 345450655944869522 127297816560078114) (.w4 124203889674496046 130961780035231566 41591576438580918 18374147394709150))) (.seq (.seq (.w4 97751787170497522 131106086567742834 173323631065506678 178388410880691454) (.w4 115476429943542738 132650221859967942 314665017339876310 224265898538376081)) (.seq (.w4 178671689740648554 65375662247680231 73538093087787618 86349293254149878) (.seq (.w4 34270336596774446 171770738064952558 119421172728923730 166707079017858414) (.w4 178533357343806090 22025934820807622 13723139918201526 257198990477821554)))))) (.seq (.seq (.seq (.seq (.w4 178390219074900654 367220179533498622 129409961015707914 207524000059295554) (.w4 222439566806288426 116602110794862090 113369482500965178 183315941004874370)) (.seq (.w4 12179082156254198 257198990477820206 178670289630465294 242846558451864526) (.w4 248377660392672898 126456659852732433 223846443473636486 59463571056173790))) (.seq (.seq (.w4 248340418682234710 177402587253640834 314622179279310146 173187364452111198) (.w4 178533357343806270 24418472122848198 353615432581134 168255256013505658)) (.seq (.w4 178387947080060602 23153057601267882 171916084262018370 80716529446620510) (.w4 59472564823592150 215683600474506922 177403317183777922 166705047569239342)))) (.seq (.seq (.seq (.w4 175716077980422794 18653006620599286 22036873919143058 353615432581134) (.w4 168255256013505658 312196181261620174 3175709803348994 18655295836979914)) (.seq (.w4 178396223425158290 115476429943542738 178670289630467014 126425028751723410) (.w4 29068577368385766 59747051778148358 242846146397284090 115476430009209778))) (.seq (.seq (.w4 104221562711643078 318525008735970030 60594490767542790 67493450575842218) (.w4 66079637460290506 93944088156767906 182612472538401394 86493827539470930)) (.seq (.w4 122374413768271610 173182725841554930 80997407513842494 101544972316813482) (.seq (.w4 86489760128370498 128848913758226166 15131296607047162 253964351854546110) (.w4 265790870800640138 70731695989898 119421173025414478 178106815574639982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 81002003184684730 114493127258219246 88175448893332815 125610813454092894) (.w4 48353019094303694 109150213697241098 351072385674315946 125752804990848130)) (.seq (.w4 116602110794867550 118715642858252718 178530939367394626 104221562711642802) (.w4 351041012194806014 242852064664822702 248337828946545247 115478289911843422))) (.seq (.seq (.w4 263993757700002758 242283612991458733 117732219937298842 104499846638409954) (.w4 124765761324649406 351071470791757442 305333591228622378 113789783467168574)) (.seq (.w4 242316666879281882 29101463754706441 289428794532891325 171914606628248050) (.w4 233732951415524606 62700795506533085 233698441377810306 173178366658939562)))) (.seq (.seq (.seq (.w4 263814185048250867 263960291237239526 178388410935347806 132650518163555534) (.w4 248340899699430358 251574279944969551 105767411624388626 201469242912212602)) (.seq (.w4 265501291164796578 290422349538598234 14569939982166102 177400705984299114) (.w4 48909801335360814 178670289751970478 57042730991430062 172616301223546170))) (.seq (.seq (.w4 342204433748918282 88455601044135054 115623454226483206 19917857158531670) (.w4 53129563822037758 43278270281613842 71749587242194 38105961481051466)) (.seq (.w4 119140982056094785 87750986026132998 59745922206075982 173188021738604178) (.seq (.w4 178388410880693054 115476429943542738 178670289630597806 90285819746651014) (.w4 59465091567618495 266207654486285362 118296741969862018 70731750642562)))))) (.seq (.seq (.seq (.seq (.w4 119423169996856650 68472282086314958 121676421460068870 120967395302382482) (.w4 104221562711646506 263958573566333894 120655264223666926 172622958575682510)) (.seq (.w4 219349363548556478 375425099559273594 132650217574435990 120122201596564438) (.w4 72271399822626158 92819631606898347 213575836805959014 206254369071900342))) (.seq (.seq (.w4 177411061004050238 105767660717018414 366270694287805442 172617083008491327) (.w4 89163866876611162 45500062205413274 246652758419637710 366100919754359942)) (.seq (.w4 57639528664729062 70581388117402 114773661841296714 251576689347729474) (.seq (.w4 101122090946336478 59181937154263506 242847821436102186 48911725535628610) (.w4 120123137918700674 298718843095162942 178106472103349946 119668718649813422))))) (.seq (.seq (.seq (.w4 254953710644167814 41308001274890278 205829966152926834 59461599568134158) (.w4 46515168021513390 271701832397952074 175714364341692006 263813515103770690)) (.seq (.w4 290415473039575558 375426366369238382 115476430059279282 178670289630467014) (.w4 263960738173225874 338658445434883254 290421335719215510 115480523227998638))) (.seq (.seq (.w4 104221562711643078 241831053351133934 372472957873887326 65798411761813078) (.w4 302100043386002414 70020128227920794 343753121397278546 3738861483140698)) (.seq (.w4 115478753636582402 103799350246573422 305368221286206594 224135086796507077) (.seq (.w4 305333646809434630 89159099489388430 298719032146070862 132650367897381294) (.w4 117307631364969430 25123542287719654 3732711278847042 372506742090436050))))))))
def a19 : List (Nat × Nat) := [(2113,23112682178212744281159369291122494713910579028030),(2610,234990284352418068631068486681903703418487676439183391),(2003,1569465522324283977073434977065980597321081184255132147741),(2235,40047172057014812397645578259772596288),(1593,3367812744563937846433724707209211402506199069),(1764,2687537918008142111307384535054225990662750266),(1221,4888600518301750538693891893321758),(1520,180357525290599226658967785318316575567892395877416989),(663,23204026012851242633777152315608260306126647132224),(206,2810221963442191574854337059671275069319364638),(1660,1557195827045033679318739973372440086815631053794358575132),(1875,2687520223158807241653349247845849778644058170),(1962,27520150502702348168930586357637410663810777626062179564494864),(2063,2687520223158807241648211276205463918332035101),(2169,812258083692207485479800147227026219075437254000621017272946837020700),(2646,2111201428532088324480117448714623260011404559613042317104868505334803794073656137205359631728645)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 312230140500053625 248339353684615654 177407015146957230 115476429943543930) (.w4 168397539605812166 314621835808018106 74390944772430739 346287302542035266)) (.seq (.w4 98871360583310298 130678784525666930 183034698127976430 242847825570632578) (.w4 201469611281844478 108156775006929590 257199566125991038 18658804986881786))) (.seq (.seq (.w4 375425550215613730 178388290622264242 178670289630463342 108265589244765854) (.w4 184439774980410454 126315729156639134 83425313921109022 215401597212493629)) (.seq (.w4 62700795263388242 83390803818778238 317582352412246990 271695140756981086) (.w4 107313222108646690 345872992844190790 80996320868639734 173323502032071086)))) (.seq (.seq (.seq (.w4 115478753585859838 132650221869536198 119566097854305238 214037713300031114) (.w4 295200139589913957 98730653166279642 110973341427116014 175716339987319902)) (.seq (.w4 375420838934681586 177403317232538426 201469388085110954 108156775006929590) (.w4 342205009007416390 18658804986879118 36107465790917922 168253159996068666))) (.seq (.seq (.w4 132654199008202110 120374038363575254 186269534047114846 40467600927031310) (.w4 201504607896544766 120685654078064957 310397288802354126 366418754857799006)) (.seq (.w4 114501403709212710 75366937371676030 83566184485161286 120682411329004597) (.seq (.w4 116181440301833054 221171808560418006 89160907732887982 221206902709226882) (.w4 177405752356833605 246191200925717166 246261006067763790 42151971088829801)))))) (.seq (.seq (.seq (.seq (.w4 342485247073654366 221171203117095766 98589838361561094 343753121397279334) (.w4 118717360841238106 48911725535631482 68472501167133362 250872873129544198)) (.seq (.w4 177403295822450046 178108744098193706 34273260481259950 12179421404272358) (.w4 59461599670769370 88318351001323154 345870669315115466 175714364233292042))) (.seq (.seq (.w4 120121535896950926 103801553765211698 213995064156163454 173188936524695178) (.w4 132650518221232886 119566097854305238 338656113267645330 312228967740146070)) (.seq (.w4 177407015387600834 132650518163557698 214036136912819158 170652393027477061) (.seq (.w4 256361008170472170 247355827623108062 58055075133982114 24278288353789278) (.w4 46654488127275022 271701832359019810 43278270336666774 132650221859966162))))) (.seq (.seq (.seq (.w4 3730645155386326 174028744208450535 70442340687091598 60026344872937530) (.w4 359665193809415642 233695671118538490 62138618625074846 177411060988184830)) (.seq (.w4 118715642854445882 104221545515781442 58905169485832942 98976657315273618) (.w4 100982173927279410 94507038109403098 109286067867814990 174447705350936562))) (.seq (.seq (.w4 70757848980588266 230184629794447281 65937650143928714 302131259079070522) (.w4 323210524798945045 63967879576233778 70729807100970710 121529988791207822)) (.seq (.w4 98871798681505102 242853993260582538 43280237376639922 178670289639640274) (.seq (.w4 248334947070708626 260266380225746882 100137658598362374 321102546267342570) (.w4 93383122425809798 312230140274615202 117034678592019346 115478753640520438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 166708990283552890 178670289630597806 215370073420270482 62700795238876994) (.w4 175714613350049658 117596056665136610 173323502032071086 168257111366114498)) (.seq (.w4 97747638247297714 269206808561912062 11865739539586893 114360056421875714) (.w4 215400704084084370 281971417006409770 375418279106911714 115478753636586418))) (.seq (.seq (.w4 166849379879556050 62136685754519226 315042699552530615 20762428215601134) (.w4 22027188711925950 74098302651802354 124765018267650838 95921675967075202)) (.seq (.w4 173182893337027574 166705047569240894 375417810714169994 168257111366114498) (.w4 80999877133013682 184551110434162406 125330566707750606 126349552039562758)))) (.seq (.seq (.seq (.w4 60308077593296961 73541911173998234 116461296081372918 48343840716171466) (.w4 13722912307085934 58899396938760198 266636377994888486 118295431935761794)) (.seq (.w4 103797336110343862 118715642854314930 18367326755163458 178390214897641902) (.w4 178670289630597806 297459296708528858 43286379267956918 366274748822916306))) (.seq (.seq (.w4 14014592379948551 634321609884130 58196731699068942 119423805543876206) (.w4 178533408899138926 132650221859967950 346287885427774422 221599844869281994)) (.seq (.w4 212172383162930002 104500581136009002 70020128224250882 59744895671797554) (.seq (.w4 345450655960729234 80997407564698426 366271575068968678 232148336369370923) (.w4 14851702819064234 118299065563939522 119558293924546346 119419381835694562)))))) (.seq (.seq (.seq (.seq (.w4 132654198860090578 62138584313304022 177403411629416710 347698537694470326) (.w4 363880635229210498 297452536488331322 173182893285384374 178106815574641554)) (.seq (.w4 306992639262139118 359802619671030094 75507533033047690 59464473242438478) (.w4 105908213479050254 105482754076903082 362332192109570030 183456901846733914))) (.seq (.seq (.w4 323915183072416642 173323502032063758 35541311899634990 178390214897631754) (.w4 103803013886972590 366280770301398146 362330349599367367 48909921731544662)) (.seq (.w4 178390214897632242 120376795539772078 375420778526610918 271383082502132658) (.seq (.w4 178393801235038210 18371694814892718 104505262541545695 343753121397279678) (.w4 197281941948016218 265784033110729525 121535855842233634 33715637492450954))))) (.seq (.seq (.seq (.w4 119419381783401394 178670289751966218 91414686572194222 70441924065565482) (.w4 80715606344009386 121530362612354398 263260671142733986 212530068260254)) (.seq (.w4 40322516627423242 257205763804562558 177403192818736274 48909921644647226) (.w4 35539765707736270 259032782948729354 168397539616691154 230142214051007618))) (.seq (.seq (.w4 72974451499141062 16962477378709082 178670289584987546 348263802544686826) (.w4 59181937170254894 348293155498305066 349532764603878741 33003681916848554)) (.seq (.w4 351850275471750 46515155200836290 118298150644556158 266628969246172842) (.seq (.w4 62279080971544222 103797336058301774 177408720414379394 43278270281616686) (.w4 274435282 0 0 0))))))))
def a20 : List (Nat × Nat) := [(249,829103112137728367750838054558505240994159647991694064526616357494812),(502,23204159864965122488335353871337851356035712778334),(1520,40047172057014811659573151675871395898),(2003,1557204808612135849882593780649817883271738266566508519453),(120,2819571885944502362746185106931743),(458,105325048284225343563264049629637167708747999403632416210888654864),(2574,21270224031334923613068661937137754117),(2103,2430970442247005494550953814944471966581891101),(2474,42208120932366277658847896767280136349),(2093,446540889982601408431169514864770065105400490967544347570015790017954669071253509)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35539765874598637 259032782948729354 168257111366113218 104221562711642802) (.w4 336717375667808426 117306597160454650 260297783910796478 121386850563335578)) (.seq (.w4 93379437639699334 213999256222371490 242846107772068590 220468799640507314) (.w4 166990117488231790 178670289630597806 60308609287293842 66360210465687894))) (.seq (.seq (.w4 128987821709527426 130115654242078310 59464649250871987 88878577989526866) (.w4 125893521004104058 173184817669540094 81138015192849142 349101944845830746)) (.seq (.w4 120967537108520294 45109945097063794 223565058836465066 15131021948429046) (.w4 312233468807553322 227081709182586034 351859077223666 46658065874357438)))) (.seq (.seq (.seq (.w4 271701832568866090 34557124437804374 242846107583712438 43278270281618354) (.w4 119280117515095250 168257111356677006 54959370054861138 375426851826368514)) (.seq (.w4 104221562711643078 70552963182302162 72838309912709958 129693441742276874) (.w4 57078661626004482 34414200754867794 186689036365401326 18649184186860666))) (.seq (.seq (.w4 257346346674099290 173182893337027574 43278270281618238 178389905649896658) (.w4 256775549671903918 129032270268410286 374687366700409009 201051643511505542)) (.seq (.w4 342207087841576106 326733111021864750 128987821553428122 130115598410516366) (.seq (.w4 220468898474824626 166988553994569070 168257111356677006 178533340146631270) (.w4 178112279010936454 375422702772358466 367223138765966042 86344933805460294)))))) (.seq (.seq (.seq (.seq (.w4 123921271973287306 124063860639075774 125755807172433291 94233332731809274) (.w4 70581682269914942 194008889291507666 58055955849088242 24840177540596690)) (.seq (.w4 48069993421411514 257203122406752786 177403192818736274 43278270331818810) (.w4 178389905649896658 256775549671903918 294502310506337234 178670289584985030))) (.seq (.seq (.w4 80996320867592622 264068598808776190 254390429812327886 178390214887542082) (.w4 35827932316605183 116461321959967986 345445862465406610 118290428090588574)) (.seq (.w4 168253159991350194 256775549671903922 294502310506337234 375422702772358466) (.w4 58063359318263526 351858763170978 271701832359019822 335553682121363130)))) (.seq (.seq (.seq (.w4 43279760641434614 10633821589015762 375422664220280454 126071040641797818) (.w4 349101180324616249 85359187419932870 120402997972633866 120123133653093710)) (.seq (.w4 35821537042435438 24843720812203250 357127074202193110 118290428090588574) (.w4 58767017730703662 177407015199380282 115476429943541058 71028178490030))) (.seq (.seq (.w4 178114748631948418 178528684568415930 271658862582767150 117594359936126242) (.w4 223143305979564782 260866029371197058 117026694117529330 178388226197753134)) (.seq (.w4 132650221859964110 312235865455662038 242846335177131918 80723616294934259) (.seq (.w4 16544353729449562 184869860044112686 24278988462562246 351859077222046) (.w4 46515163792606850 114779713435671950 121386850673565086 36099279662683890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 319413258328804818 177407015291126062 115476429943541058 168399979147498118) (.w4 28218349755765710 314626491386233958 178670289639647662 256821909695040402)) (.seq (.w4 24277730332058281 212899394290606 46380915890782218 301962647424533802) (.w4 256776632000644034 168256806550182798 178667734008532666 119427215860896722))) (.seq (.seq (.w4 178423131451624658 178566012055659845 126146242145101145 178536145073541910) (.w4 113789242517031594 103797421793938734 122904465582132354 503703035123126)) (.seq (.w4 364307103953921142 117310282259044226 219624121394730034 95211790739901446) (.w4 60027422909466274 111397130193144922 173182803142710266 112667087603700542)))) (.seq (.seq (.seq (.w4 168256759135013350 131241408019894962 366273288554482182 348680707594816607) (.w4 366272936359039694 117314684815321203 318706504226245790 203728005134747298)) (.seq (.w4 366272936358645026 129839711271166391 327567597291375182 76493425629667030) (.w4 72271584545285206 59181937162390118 173328759226967562 347836226601422078))) (.seq (.seq (.w4 118018939038405666 68471543589182614 375418017104334338 131522350511361398) (.w4 219385737787544498 35827069049835113 327856455316867662 84659880940211358)) (.seq (.w4 60026353478207490 219346258369382862 181350808798172238 364308255239507226) (.seq (.w4 112663527074370362 284363945744205722 121256803066773938 347838116398961622) (.w4 31464789954635946 129130534773392334 277466421653481590 228772367338644598)))))) (.seq (.seq (.seq (.seq (.w4 106893423191462994 348679985792879550 345443749373486694 173188936356667830) (.w4 103797520575959870 166989043663572098 68472488213418674 58902648552622598)) (.seq (.w4 303687493316316818 127445975524775505 182616879260961950 118715672926692966) (.w4 131383584463588562 73396783181703338 266494596900654238 34273518143770114))) (.seq (.seq (.w4 186271333850227478 35823263811309162 183032705023420006 88456597432637150) (.w4 343753121397279746 118717360841238106 68471509151976770 131379783585958406)) (.seq (.w4 126177852299871882 121246112884006802 131241721704688046 129100729000727474) (.seq (.w4 186271694687241166 182608697275518030 109148805226760650 58902648511468418) (.w4 126174558101117018 121246112884006802 173323502216483798 112663527089048878))))) (.seq (.seq (.seq (.w4 366274727372328602 335458066631920735 115478753802259114 98983902647356190) (.w4 110834369170049794 179935805984278490 68050589360000270 14997219585134198)) (.seq (.w4 348539802328665123 126173385335183674 121246113037356066 62279394529846614) (.w4 173188936350240206 130256559242022210 336296022058701746 221039200343659478))) (.seq (.seq (.w4 94084825645124046 127440259174697578 90283101174439726 334747966496376730) (.w4 177684517278915514 178669941604814522 375422664116604534 335871779356976427)) (.seq (.w4 36099623420634906 115478753636584634 121249359961722514 348539802328672027) (.seq (.w4 126173385335183674 100136799749089050 25131857366943466 132650505337507190) (.w4 173188936367803486 131522621111602498 118577356661035954 327466098854004778))))))))
def a21 : List (Nat × Nat) := [(2092,5152046513880013661390099672457221),(1727,1427420576919774484420828502707719989463859242),(1267,596749366179329330616788967488),(1268,5132046383019097776359458842222731),(2390,1551065844607538566885761192734148473703252038659057360912),(2588,1569455793016283938016022957536781066099488856597063671813),(776,2576106203608093537445137143177221),(791,22016366376185696502439954730736638062187562614831),(2326,78813069455641561380095987826101839735072725867408273901017199836563710190475602924463193810654847078855799763714052)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199082422500658689 113367618166924634 113797716177650674 117449044027967206) (.w4 351072596183819958 103797520578186450 177403617823754970 60309416772872362)) (.seq (.w4 289432011454617934 348680922097197978 117026204749204138 112663527074368834) (.w4 303045929355251354 53269141613517918 302943553450476906 114490975424020914))) (.seq (.seq (.w4 348713078441182194 354173893223580313 214421455798732138 115478732109450510) (.w4 70440944798469270 60309417734114618 100138161182803926 5418540477420206)) (.seq (.w4 206118291696975874 78471692074159394 25128369898984066 97885120089884698) (.w4 59190887868468486 70440944815507398 100137890561199358 168815242377726135)))) (.seq (.seq (.seq (.w4 170927168075146530 80716838912068898 15414506956065362 38633598231969930) (.w4 211125564933150 199214651376730114 311387154203876290 119137863821102778)) (.seq (.w4 353046945442761390 96759898828770286 70018732316493458 67626487081666518) (.w4 62279394550155290 251009161244642766 18369173658469066 112663759003386866))) (.seq (.seq (.w4 173188936368982918 115478732109452094 104222838298973126 178388758888648338) (.w4 76365714789298 21606724233659866 118014455209336286 64960897278477978)) (.seq (.w4 326725667751404622 73540584280627178 297030319675868918 173323287273738890) (.seq (.w4 34561170292280574 119285142592891310 97745658309053650 257172556368643814) (.w4 117867648823526514 71990839851811878 64811453836240762 335454377051883330)))))) (.seq (.seq (.seq (.seq (.w4 62700795342823706 126172371681085338 275783507503939590 327007602366944226) (.w4 113789242247940350 131241330805248830 130264002330305742 177403128203650258)) (.seq (.w4 265228337514980563 71685200872490 193873391652512174 121246112872071602) (.w4 114491001231058130 331511158986975662 633650792731570 193732022575634606))) (.seq (.seq (.w4 118011405743099194 314061256604060830 64953252220439298 354308763736147602) (.w4 117589098634091002 113367691258958686 68049292343448238 43421013524287094)) (.seq (.w4 44654881618071186 224128201969435046 131239685788998086 24384134699223098) (.seq (.w4 181342029736509454 113653384024366142 342347550645357834 61575638634014298) (.w4 24844055829218962 115480394502439454 331651685970939030 43422654242687706))))) (.seq (.seq (.seq (.w4 71578055148806 119425875698589222 117026844537589394 117734718351314082) (.w4 70018264317631494 124343832384444538 44724476008796786 58202585739756213)) (.seq (.w4 257627830314013730 315895740227325194 115335735414426334 193725734974592330) (.w4 21604413537984794 43425802297082362 117028506874348546 331511158989196590))) (.seq (.seq (.w4 166706537917646570 68051714704872074 177409725278129782 64953742082612775) (.w4 126173071919096902 62280313672375846 177409725278128186 263679456364502567)) (.seq (.w4 274934534180243190 260444821974877386 35536776352306422 375422384978075174) (.seq (.w4 113367691260529918 113791673450303122 299139294634483239 99012437383913778) (.w4 96760049142671182 59463420688796470 354316687961032646 117589098634091002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 119278665769882462 36102664077380066 48773496449964539 101015434092942302) (.w4 122937788832359773 64811750350067938 124343832368188718 70442357859719623)) (.seq (.w4 62279910071281486 86916666162120762 14851556868294330 103663964273583454) (.w4 173184564024911450 113788159968873726 124343832337648346 174028490880358855))) (.seq (.seq (.w4 105767411720985582 343753121397278662 97744086347228762 250136244319488254) (.w4 178953147595431154 55245555759682530 178948766578450062 111114387075470306)) (.seq (.w4 129134125453215610 345867950523614754 14851556997141378 232150376158142606) (.w4 375418351887391226 119419381783401274 119279026543725778 74101270531876046)))) (.seq (.seq (.seq (.w4 68054862882739166 177409725278129782 111123058654029994 62705124814030646) (.w4 130255262130703874 331651685981947626 322649300311839666 169238146154955434)) (.seq (.w4 294223120653811714 74099372115428290 271557031954944994 113367691258964398) (.w4 331653305424350866 366586430548909607 15418999343226261 35821653197000102))) (.seq (.seq (.w4 95214462227519214 117592830933272234 121246113178522462 166705782247068594) (.w4 326831235078099594 117028511124366406 258472298145817683 212517182973206)) (.seq (.w4 318700207742058498 173605002918038686 59182250808382282 168256806367078066) (.seq (.w4 62286455553987186 90285175479534282 366554638927597174 113367747334180158) (.w4 118048982280113406 366271776943573601 226376866609670131 119278592736038182)))))) (.seq (.seq (.seq (.seq (.w4 54788976907845786 99014524738011718 282396678949637382 5419774184855122) (.w4 169664172797788162 359799278376784602 94226774427767682 75648760164190910)) (.seq (.w4 60307819850828630 70441266913150634 117589098634090554 220468898474955614) (.w4 89017228094416078 72976362788554638 375420890514001410 124345142332820854))) (.seq (.seq (.w4 271556585235223490 131241700185941202 178108735549938422 219450253744868242) (.w4 342636159496036618 82263906613693742 211178287127400022 25131758577454630)) (.seq (.w4 189091469381668538 217796630098938338 182753910074444238 352057208843871846) (.seq (.w4 70023740354007890 62278415538521746 60027654879775690 124343798064948978) (.w4 366554763531192838 131249165025479998 242846550056963446 173180659953503382))))) (.seq (.seq (.seq (.w4 115480523167960710 366274602808185798 224830772932417583 330106425474484834) (.w4 205830391419570638 352060189709636682 70023740354007890 59183229949643722)) (.seq (.w4 350798826537289386 126173913600037726 130255262103054514 117028510980975022) (.w4 131241167595048258 331651685970939198 130819509326122358 177407015203834770))) (.seq (.seq (.w4 293060757633176526 271556684204803058 178388771669216922 242846107772062610) (.w4 105169269836420018 73897405254982 118715643023793334 345725228680809730)) (.seq (.w4 103937798503994170 59746300226119246 178431128800659102 374572827417714417) (.seq (.w4 36102810390178094 278143781835834578 115621823379736170 119556752080054026) (.w4 7842094 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2477,189218099470061744397706349677700767260689),(717,2596462903820272190408214612008967),(2515,732326870302380386215712569685845583421468),(2454,1557195828506669122482794452520015202182726934720691658780),(1852,2596462903820382870880903407984647),(392,15347194612551400456108692036977633178717851279364),(2604,23020067055439129588411780971998285010776111587338),(2501,5531257287283769388343604819596854008017854638),(740,72845381613687662428807232),(1267,812260551999260260214844939343340620461845701757423220963915602198533),(2635,6184665750341549615141410028731865142045936082201447615888001564707782670),(59,14285379742040153421438275256551843068663895039869907909460509473076343550317575689408509272488072116939017659941755546954845864356934386223404639924928334723645444)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14571774206214381 375420722998218186 117171370132442366 103937798503339046) (.w4 96626995362597978 43418616925063890 115343745655186074 345021562946132402)) (.seq (.w4 178106815630480190 59746093995329714 131100013673121438 319406910406993506) (.w4 309517178230870962 14997319516364918 8377576399896658 307163118307844762))) (.seq (.seq (.w4 99719573679181006 375421251272910582 178106815644896510 177409351590939906) (.w4 173188030097460494 173321397654195490 78323360860932870 366278678676440738)) (.seq (.w4 311670639174133379 117034678572230466 177409351609293558 173188030097460494) (.w4 97325262771260706 366278678676440738 366550790619703031 43424986267197538)))) (.seq (.seq (.seq (.w4 58761541479891970 293798952920261266 34551519666962502 291687956054216138) (.w4 115335035606470002 375421220987019738 117589747247025406 118295144241891998)) (.seq (.w4 59604149628242694 58764951684844162 103945220208403318 173328746118450498) (.w4 104219084557196022 366278678675916434 33848029869811447 231024115777733130))) (.seq (.seq (.w4 59190698911401606 59042964906773386 375426615686014542 242846107583845178) (.w4 97464286412213570 366274727548488594 68896973032171139 103796872035896082)) (.seq (.w4 196229216423839462 344183584535684654 173179375707952570 98136265107507922) (.seq (.w4 100145170796186574 190210505930376938 109283228914621370 114632009496592810) (.w4 117167483185468218 25124564694144038 131100941315411314 242846180533937794)))))) (.seq (.seq (.seq (.seq (.w4 231067228498498482 99582229165443929 181627018317996542 103207010841332386) (.w4 103943948878285834 311674414655284738 181486276312635814 131100151149300386)) (.seq (.w4 254813470293463986 105203246194429118 118717141877460182 270329500070382754) (.w4 190632430630799149 168541390913738014 774419123864254 261148097038843906))) (.seq (.seq (.w4 356147134567745334 117595880387315354 117026719858762902 97464286357560054) (.w4 131100138046956406 231021147661603762 62139073755818414 356174579401557758)) (.seq (.w4 117026264836941661 31322618076171142 217229556790271054 71007811760491938) (.w4 130966792198621162 64677661556411718 105345220736784306 124201862400380118)))) (.seq (.seq (.seq (.w4 107596406348385554 65094036958160526 59744869896488626 97885918982376726) (.w4 358813836578720482 311674088237770242 113788155622008714 119419381783401274)) (.seq (.w4 319406704256422950 103797078408366754 18367326874832526 356176834286000550) (.w4 347280200080624357 62279394525652922 348684787590177434 18377110757901002))) (.seq (.seq (.w4 173188936368593318 117169394444471550 95777274929550374 314446735290738306) (.w4 119419330180220378 168120990924841707 314487253160366770 96619255782118458)) (.seq (.w4 124202656775218190 342635038370237278 329540348782382350 114631785964964134) (.seq (.w4 178106936019587902 95775320591109378 130121555534874246 104226695132681138) (.w4 116604537665259815 3873783705049142 166708689827471794 117167483185468018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68479643720681094 324755342994246806 60027534842071854 173320113226852150) (.w4 355751108357067578 185430013999646225 115617820328272186 45388559423316250)) (.seq (.w4 275212164943774826 177686510201410530 59745050560499386 115337990249317558) (.w4 354731779420392274 100707012627080714 60027534842072334 82411310700898102))) (.seq (.seq (.w4 375420722726766334 118715642854445882 181484566960344274 346850462867723306) (.w4 131098763662920594 82442397731595126 109293845982420625 25125281761788330)) (.seq (.w4 15270092931112595 100707583670944726 117167530670755086 63548390096176774) (.w4 193867653550612915 34552348434832202 196262218148547738 117878141551314602)))) (.seq (.seq (.seq (.w4 103656332079729382 344183975615073570 311665257523650994 82405495274806930) (.w4 173323502216482418 117169394448141566 113367021304222758 58761082134661794)) (.seq (.w4 366274727548489358 168398166758297203 35539860437406382 369472709483103170) (.w4 118293649553427670 117591336539592806 62986195866289634 18367275442965874))) (.seq (.seq (.w4 58761872193946610 375426997939146382 117169394445915058 311778469678222034) (.w4 119556941232411598 353610058518826458 117034678498695690 117589145894849838)) (.seq (.w4 72271936624856354 130684063091986082 59183002384140018 173328746118710926) (.seq (.w4 103236232987871902 366278678676440738 309552172481811407 36100490774517610) (.w4 311382459745373370 494228526897003 198659063245774826 71028063802566)))))) (.seq (.seq (.seq (.seq (.w4 287606504345902810 53697831037607643 129409166587527170 277887263947823494) (.w4 126455388798782786 15275431414536042 375418016841801710 31038987771092699)) (.seq (.w4 129973310436343834 129410764309203546 130677513267905486 2470317135036850) (.w4 53737993170128258 28506357247184477 496547855139314 280850207160860818))) (.seq (.seq (.w4 199214638628803338 25125629656112578 177403317361125806 28048424611545770) (.w4 5137788176368114 171497200168671622 23577495945417486 23856097592549146)) (.seq (.w4 37513019799442406 236509351350960886 209213657460442614 2471683070692678) (.seq (.w4 249883003431223730 126455388572817378 25129533963835242 304911288413654402) (.w4 117034678514420774 117169394444471598 95634711873393706 103656770255005282))))) (.seq (.seq (.seq (.w4 103233977890441838 94647779893251014 131810023075939986 173328746118711026) (.w4 177407015135028086 166290311623452842 126453661945503502 233278269022866758)) (.seq (.w4 118717485339977538 62561402128239938 96197537280756430 116328907987686250) (.w4 78323936640041482 103656332103191842 96619857182664270 97470075917764258))) (.seq (.seq (.w4 366274598723979934 267617494796371875 119425871637708802 18375019284333554) (.w4 129972017730856139 93238614037037202 129410124225645998 375420804304540926)) (.seq (.w4 208821475452980610 48209240701084481 217967951759082086 84372152248110509) (.seq (.w4 115756741022910862 361063020922080878 71101066583490 115478680655304754) (.w4 121668325351951594 27626105097098162 4895861142520306 0))))))))
def a23 : List (Nat × Nat) := [(2072,11249344911093480119567541425888219805612849333695029050482692),(1390,626470505739640462626874597515),(2618,626470505739640462626874712203),(1920,61674152601649876874636261089787156797822611304083884333238631965135200975771370665623557),(2542,5132046383019134669823963338735755),(2234,1557126172437190645360008521823258717791605189874121123182405099012106),(1956,1550074675511429166088654916087126735861309457),(376,21270224108090531258925540803359399981),(2269,72845344697677118826340416),(1498,1416266116279159019991002863329027515616468996),(1267,4888568330348796860343386909442106),(488,22016176818489548614933263383359402415905418207279),(2354,95792573333854119478649589205478508461502580637401092),(1548,5753826396094648203187143266118005149199900684),(1483,16836362568821652433133940734252936982638810660509547084606691821364636475640459863448325123615413127166040309766),(34,15468446165846389026617802941760880838656408651869213197189132)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 28500065321681033 303790048385761466 70388071989930 189791153824662130) (.w4 238061410806727118 208784534278966702 209213657460449918 258613911927196998)) (.seq (.w4 308995840824118454 113508252608695682 174871674457892826 307162710215037818) (.w4 178388316313944586 78322742368734882 103232904156220358 60307922960713678))) (.seq (.seq (.w4 103656332062688914 60168864806145314 345732169312700046 173323502216487442) (.w4 177407015148522750 181625304448699602 366279060970080978 103796940976596579)) (.seq (.w4 117728280507813118 45532213450443518 492592118826094 633582846019194) (.w4 253121885566080438 166847881049740958 178814733779899407 131914344712052118)))) (.seq (.seq (.seq (.w4 56931962669307730 180923601116530298 48771756848520218 119419381922599678) (.w4 123219259606240514 493326693995535 178953182051903894 36100490928787130)) (.seq (.w4 126456440890525606 114773691974225538 106053074282685150 59744869901208326) (.w4 375427706380684106 117167530482537394 95778588982842410 117588643333211878))) (.seq (.seq (.w4 117169931504360151 78050153885111739 117029193841182630 195732583985908898) (.w4 59750440480479753 354591213737807490 173323630898128394 65485494195262506)) (.seq (.w4 329539833661164158 62137523331868162 241757359093912378 14996163952712741) (.seq (.w4 125893469460169730 62278161914468338 375427706615958354 117167530482537394) (.w4 89160567402107946 215683527653270350 177402771715197714 215718308170894594)))))) (.seq (.seq (.seq (.seq (.w4 18651765446350109 43417972805410706 215683914021536458 115478680626080174) (.w4 315434478997015810 321377222302697958 242852064664817274 80720060008539055)) (.seq (.w4 73400396496965218 253127464674338562 58343297458441454 262273558934388738) (.w4 103797396023481146 97463650701610114 59464451493003978 59183375984698194))) (.seq (.seq (.w4 99293319655131978 306184862109861538 68612568718971946 171071551823088290) (.w4 166148402866225682 62280124723560882 63553896052500714 241720160570251250)) (.seq (.w4 345727075723451126 117169373051819030 255547683035351954 58339621261874821) (.seq (.w4 185562397832315854 73398343492901914 203725312016058354 117167530480435730) (.w4 97463650701610170 59463790350500554 62280124625134418 119145530377316282))))) (.seq (.seq (.seq (.w4 101966133619526398 181623668185441802 68612568667067198 321380636790557346) (.w4 177407015263079634 104221545705711202 317856959815523423 128851113015707246)) (.seq (.w4 222441057101742418 262686524271166414 261148303440422406 117028356357692510) (.w4 114634143970692418 124060562338808522 368524805116069610 59746093998476602))) (.seq (.seq (.w4 63552320012880722 99716099106346026 215683274042836894 242849912871003054) (.w4 178113039263929266 220756170660350866 190347618356888234 255512958405776322)) (.seq (.w4 118572100706566578 96338502409324266 375426594232412090 117589094351702738) (.seq (.w4 115484916954236686 319409143854865110 255554645165413318 229899946578741933) (.w4 34273192750029814 18656150394965230 90285192685496750 167025310449602178))))))) (.seq (.seq (.seq (.seq (.seq (.w4 194721428408697057 222441057109213522 261149548959956994 166849431625208458) (.w4 114634272915917974 124763858603147978 96618985492516226 173328673102431906)) (.seq (.w4 308677589258014126 5418395471517826 132654585555784994 73398081512739462) (.w4 72270738443409890 102390141344090750 173328673097190226 181627267191999698))) (.seq (.seq (.w4 114634272799788182 130676851828262670 124763858603147978 366280770435222914) (.w4 306038983625837407 324754879065426982 100699766952758914 97464286447208206)) (.seq (.w4 321381465850579618 115478289916307042 322752828447200198 267446032105546494) (.w4 342211095104914058 342243522050462522 48349552826457941 282811993592758894)))) (.seq (.seq (.seq (.w4 375422389413291518 117169394447486206 104226613579813926 319022115654143342) (.w4 132650891979725993 2472524742730602 120973584428368306 321242639592394182)) (.seq (.w4 178108705669581954 118292781985368786 103241451147955074 342346931924700102) (.w4 305509083439633210 123219637526276465 119560523145618590 127721734041049498))) (.seq (.seq (.w4 359155927679838 13727142986711046 45247491456827778 177968019548340730) (.w4 124763785684128702 315189583396933306 36100490774514722 329540688117961498)) (.seq (.w4 117167483187694846 103656770182908626 98166230251932554 98025483951868526) (.seq (.w4 130680296459544066 177406980791534282 223424711073049006 123216716990973990) (.w4 342211335758486762 59745930808724734 25126926947519202 130677513266211246)))))) (.seq (.seq (.seq (.seq (.w4 168397539615772122 29203237346911743 257768395887805254 30613957834640990) (.w4 781664727532294 375426499696852994 177403592012795066 232683984102429298)) (.seq (.w4 129380039079561254 92684176859005902 92716234609986886 251856137092533853) (.w4 105207657100676654 118717485583632970 116467131836896290 119558972667141922))) (.seq (.seq (.w4 209742583746728766 86064871898942702 92684176849704762 181349984027610734) (.w4 169385957694182430 118715642849863166 93945883487964418 59183247130823122)) (.seq (.w4 119145740741446366 60027702123767590 196263970328218342 358813823681103770) (.seq (.w4 63548707742482866 59744951534162714 181486276510288610 113374550334441642) (.w4 321380636981267842 319414280634698962 177407015203834770 303923514611771351))))) (.seq (.seq (.seq (.w4 129978107833418570 30050986609019126 73055366745646 5421947419041582) (.w4 177968363242200234 15280967629214654 90288830519512538 172053518874904474)) (.seq (.w4 130678471009829578 61856825617883626 103656332098340514 215690704565898530) (.w4 173188936471618478 178106815699557110 113373794389267494 241755001367628450))) (.seq (.seq (.w4 305059327349954469 105907925720172286 227476276265944730 9078012776751390) (.w4 177403261348414398 375417810714168554 182221488738603770 25132282686672305)) (.seq (.w4 375417810788619186 132645445928657839 14574299606614018 120125006177829122) (.seq (.w4 177411061196459342 62286142178501551 14295056988343174 375426778685836754) (.w4 13343478 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2456,596749063763280866741136097344),(2519,626470506293096829134409138315),(1893,1416266117774865068471058298575088132804517893),(1390,328071252226521133023267247152475933311034),(727,103678539188306381309504322467372886218484815794449810521068093487),(2239,2921011162296874976596722503098385),(1653,1025076921560745410874456621209),(1717,596749063763280860693620326458),(2167,626470505739640462627277250699),(2283,18270688545807738872098315892835084885796256702511),(2282,76473450353626659064881291),(101,1226135630312385765654152502782942253392480905766065627146)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 14323589395841429 24843372983291229 118717485583633622 78462892278467) (.w4 58902347604104762 118717485507740894 33707188987432258 89722984852466094)) (.seq (.w4 26250004822953318 180925151771430238 168257884538213394 375417810714170290) (.w4 50174663892634754 363457821523510922 58483446648080886 24699435649532838))) (.seq (.seq (.w4 177686510056440494 237920411462602426 170934649753640898 113367571002102706) (.w4 117586732047207658 33708722364419202 342458464994666926 4293247433774682)) (.seq (.w4 317433407133647462 119839000252980478 35539190243595186 66501631135908362) (.w4 114633916315666434 211320957608725658 119137679123614510 101966133619532186)))) (.seq (.seq (.seq (.w4 59464554789676554 68614814994604882 115478568805016494 117595919233262506) (.w4 178106472046074582 105950695039503614 33576982825209277 58906247527337198)) (.seq (.w4 180786553306808322 119421482036958878 25125230133707762 187579344596051638) (.w4 232993748873317813 123786624763627930 123923406776898222 5286385555938698))) (.seq (.seq (.w4 118717287840156862 35539765705775862 114634122496246282 177410244876765086) (.w4 359062241625319854 105905726813708270 111256014926187834 113508402963482274)) (.seq (.w4 305622376114759178 321375993930909598 97188545350140310 59463618269350506) (.seq (.w4 177402771703145298 117167483185468222 104219084561126438 35546766502470518) (.w4 178114748564046346 298300048406711566 124764812085239206 53280055346400434)))))) (.seq (.seq (.seq (.seq (.w4 177403214151091562 116323109793500414 62147057951245298 111115190232516350) (.w4 314066994781947702 62138523943111446 11899822492190462 261146602293497530)) (.seq (.w4 33708254114677150 53315780705062362 357686132779196909 126464021456946994) (.w4 177401500644476394 375417810789403858 176420180853099790 100708550147509130))) (.seq (.seq (.w4 62279385939511054 348684787590696458 131802283603198666 177407015146949510) (.w4 319406704196390098 116322714870942370 178114748564046346 282257139770887047)) (.seq (.w4 33707287783476662 115624086860791810 112670162890200890 117167581969716146) (.w4 375417810714168018 127722713303649411 199918845824929446 15417349916000482)))) (.seq (.seq (.seq (.w4 123221097913065454 282252509733785274 46937423568899678 33566142244913766) (.w4 270014116326870254 373167677428007626 172625127606525590 349954525996978978)) (.seq (.w4 100419545973460642 60026525271395270 103937626686555810 344183975391071106) (.w4 116320618622028678 345728368300333782 117028510980975022 119421172901940526))) (.seq (.seq (.w4 181627267192001478 345766572042291922 297069124796358905 355162190916165245) (.w4 345021562732221242 57779736801153854 182328437780322974 99293886588980382)) (.seq (.w4 366278678676440738 255375961771117747 244004915647419758 169805245302117569) (.seq (.w4 193026982402662002 42433407432334102 224866034500932627 284926522215042554) (.w4 216667212368914806 180780806352342422 42441417445678718 117028506874348502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93945883719175426 66501763992848210 353606412029068954 280422961195978054) (.w4 181484635836189542 60167116765598762 59183122692774834 118154535506740878)) (.seq (.w4 118721818931432370 345021124627204994 59746300161758014 105388372344243870) (.w4 22594360746514197 298160811038153266 45247517005645422 222294869314438246))) (.seq (.seq (.w4 21755081193226242 166286477282060142 117028506874352242 117167603500784374) (.w4 36104455336693026 261285513501836498 304356198084321238 283067025564699970)) (.seq (.w4 373455620618262774 14851535257019326 166290858258926782 124632351018912974) (.w4 173180694319795634 345727178671066366 103233814709472526 66501351675987794)))) (.seq (.seq (.seq (.w4 353606412029068954 117166929114764646 119559629705649954 230605987610302950) (.w4 59746300362164478 103656134535349918 98591899942200910 242851901388293778)) (.seq (.w4 260402547868898226 168400786619696646 118293434634146478 186724517251327566) (.w4 56365374846337685 115480540442467862 168122381557793794 278035453371686262))) (.seq (.seq (.w4 54963686767269450 115335031019210178 36108470841966594 130397082160139934) (.w4 230602023336747690 375428041368607206 177407015148522750 97464286412213458)) (.seq (.w4 117596722219131766 103937798503991966 103234128293340750 94647779893251014) (.seq (.w4 366278678675916434 71578055124803 112801855261447678 193025174221429846) (.w4 118717485512725522 34554547401854162 191584424022452654 193032883690610970)))))) (.seq (.seq (.seq (.seq (.w4 55105686722774286 52143245878558730 49752276287555026 93522773396357998) (.w4 121530427021657490 173320693063295242 58765312464981246 192319540943951887)) (.seq (.w4 16537150979113634 223424291191852390 120829746055681850 15135093347911518) (.w4 178106815702699198 97466253510380802 106048564463209346 94647779893250054))) (.seq (.seq (.w4 95069975177923430 34560418622670490 118300409777816758 242847825506412110) (.w4 90294555770424574 223528127623930742 193023194241503962 119697695833922326)) (.seq (.w4 59321944523479510 177407015148522750 118299606500053958 72273989619754574) (.seq (.w4 58767266620049058 42443809596574902 308674308078904930 15277235450871810) (.w4 219067274446439114 102955973272341662 274654545185280870 114491001231057486))))) (.seq (.seq (.seq (.w4 115478680626080174 345724614518838214 103656770182778126 104221399700671370) (.w4 78323382299331446 353612304724461218 76447251933354 51307342211389278)) (.seq (.w4 73398330385564806 118151756483463778 112810178886307286 35825101863061762) (.w4 73871473543427 122231240957427738 93239090762416802 241863758288194998))) (.seq (.seq (.w4 81420418765621506 116461321815395774 181625304390372606 103937798503992018) (.w4 93945454061889102 59604149630863826 306879895152692070 178104058487309958)) (.seq (.w4 177403390169655726 193833462473761654 25131062923952190 168962130082569427) (.seq (.w4 2182610039406890 258042921774678022 23468742942458522 255368887785302405) (.w4 37086005548881482 119282943448384102 259626248566802054 5981868463689))))))))
def a25 : List (Nat × Nat) := [(176,5530933299756431593978001288709748080242974736),(2628,2687537918174295593453571406843664137603604522),(2456,72845344697666120690139200),(2110,11249841474820305967598649507543257315607924558337638217785360),(1951,34397932626602706261177234644575428613),(812,102855083874250666233932305673838781991028941941115737453906460676),(1733,754942687786484219603377922653207591392143329280503722124007897694212),(1597,9086997403815146897277672171503680),(1181,3142039692435608215208775472306295480644558622062449449700505630438667885818264289285),(2037,459513674875396361203698500693694245470192172797876989599911718886454004956643332),(2512,40047435728339659131369735483233402938),(421,328068593486558487603922569105527527653405),(641,6902558599526064680422922848152507696834691072526185030400835434162823182),(1844,228173146783647802736792010741260205447469504046087636647782113667348098237854964666045939716),(1392,4237582635541626263269104831151842053962825732)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 37086005548884493 1167066149358910 308712837022416958 71543418978598) (.seq (.w4 232713167188989378 90291020880481730 21747410341011554 304908535371861198) (.w4 117732245669090150 375426679904079182 115480523227991294 319406704196391878))) (.seq (.w4 118292777502451298 173328746118712194 97321929651456914 94647779893250054) (.seq (.w4 353612304723936914 230565148070577814 166282006177451222 304913693536619862) (.w4 177411061009812518 319406704253144366 103937798482889998 99293478619391566)))) (.seq (.seq (.w4 59604149630864246 306879895152691842 59331401983665986 166327704576002838) (.seq (.w4 22876256501178493 318700706058928782 5420160835584714 355159068421193734) (.w4 375422320553431730 178106935954707378 95634711873391874 173328746118712610))) (.seq (.w4 59604149622737810 345723433623036434 296332081571408042 39618984041324298) (.seq (.w4 279611998250019174 13440746099775273 119427138645721090 191621882887505542) (.w4 39618984076189978 26396260450009702 493450966008594 171634600739144306))))) (.seq (.seq (.seq (.w4 279575022790188550 113938045739402194 114771875048918346 120120548260784486) (.seq (.w4 89018546698784022 109432702571189646 118717485583633774 117589145954749698) (.w4 59885633195543842 94649111369942990 113506577562404498 173328746114914126))) (.seq (.w4 306879912333085370 109469759309810942 10349361709121569 309552107820875814) (.seq (.w4 115337969010157374 177408909446809494 60028148813073662 59604149628241574) (.w4 306879895152691842 366278816409518794 200762648040081063 37086005651904862)))) (.seq (.seq (.w4 287605967363834470 281659676521598274 309552107790074982 119143060675699270) (.seq (.w4 311383520611998654 173180818781708386 64108973420645530 117034678447441558) (.w4 178108705546112302 319406704256290050 118292777502451298 104221399700671370))) (.seq (.w4 59604149622082310 181527353587999250 291403495842973301 306602328698592630) (.seq (.w4 192991442672484966 42997005679133882 362047208122158682 187114246737953402) (.w4 270436354668560802 177404764475170530 25121729751878866 185254209230940590)))))) (.seq (.seq (.seq (.seq (.w4 181099488785404962 113938045861957209 26670624017809906 16543606462418346) (.seq (.w4 114771870577917966 306597290566557990 280842394636984642 216344101721286) (.w4 127584058918116726 278171294358902586 340798544724959838 174735021589335222))) (.seq (.w4 210192102540907382 304908535464398030 121389581990953042 353608478143876730) (.seq (.w4 242846159071029678 117169394444473266 117596722405509842 103937798503991966) (.w4 70301556018193998 106048667535608694 59183002274432674 59085738675340942)))) (.seq (.seq (.w4 175151302799989301 233281915497288554 307163216964946798 59042926172636642) (.seq (.w4 59746214264113330 59605936335031178 177411061182965326 115478732109452094) (.w4 319406704196391878 104219028666918498 78144049883306 52715314230140294))) (.seq (.w4 171066986224485718 58767034747392762 36100491103871291 170964366640356466) (.seq (.w4 42441975820526865 254805559981442006 261148096942112790 373172066878169402) (.w4 101966133587679614 181625351688889866 58759518549117650 375422664103103746))))) (.seq (.seq (.seq (.w4 97497817113889954 68893382451601913 56647561763982590 177968401641964082) (.seq (.w4 132652876198515642 200767917873240242 34552348617547966 52991124073024722) (.w4 54959370069280390 24699766604496898 241118840449073174 11051679194090702))) (.seq (.w4 71578055149738 62983000414035198 115478732106434278 117167547555710434) (.seq (.w4 115521750558117118 119839871950592033 114771423952443926 48063461017327058) (.w4 120967330854929770 117026810067355106 368628344798390702 256216263339082962)))) (.seq (.seq (.w4 99859881671985178 298152706347304682 54965958514639974 117587964719074670) (.seq (.w4 375463891550407934 74416770982405 48063460921648146 113402690855830890) (.w4 132609974640778057 774810193564970 168400351876064062 194151413214154042))) (.seq (.w4 113510099642946902 73398330638803726 68892939931421886 119419330250345906) (.seq (.w4 72271730458955010 181632184915396258 71577782522686 115373075914497278) (.w4 225958085579448133 99012437569768762 3469365679166 0)))))))
def a26 : List (Nat × Nat) := [(1392,386137503008916013815508883936279007598159114247864324),(2649,415045892725216626498495682779618591573662730691286365289271033327883670968729614),(1986,212281337245466927326676078481445681048352965194816443716768727044),(425,245492429447905673403222463754956097085880637297566858072248870071252635052329751915456987140),(1201,25912660696435507490602771856333717318549628482131287986978820),(1286,314473646016437487651428622378),(2602,596753295188243078162345353280),(2126,11752009579977968505764419066768325924898095746131025060823050),(554,328071252226521133023267436305310624604176),(78,167629397993948385006439700060877081085616845507371037),(820,180358073498670792628282053318138349180521187250020399),(2667,1388533526624770171548353879369732935388080164883292590246449562116112),(805,2609376406494315057441034310571360503246217261),(17,10466040305916829869727774320861201),(2255,234137366354175776048510478604511180333098),(819,433575116104382336827291349510203894054635594646573503697855440798838120589262865),(807,35273373192878130419919075861666902111912982692961485466001465597419950809102830402772309874804350993)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 57 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e636ec6a90d13161c2b0c5468a87150829f453c0a7714d229644f2096b12aa24b047788d6119c222042786c00c6017f02c185680ac014f829e051206ea07c80480014 else (if page < 2 then 0x289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410 else 0x291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450)) else (if page < 5 then (if page < 4 then 0x299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490 else 0x2a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929ae5358a6a94d429a65348a6894d0) else (if page < 6 then 0x2aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a28544ca891511 else 0x2b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa99552))) else (if page < 10 then (if page < 8 then 0x2ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac99592 else (if page < 9 then 0x2c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d3 else 0x2ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a1613)) else (if page < 12 then (if page < 11 then 0x2d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a1653 else 0x2da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a1693) else (if page < 13 then 0x2e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d3 else 0x2ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c54b8a1713)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa9754 else (if page < 16 then 0x2faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb1795 else 0x302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d6)) else (if page < 19 then (if page < 18 then 0x30aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816 else 0x312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46160c2b9856) else (if page < 20 then 0x31ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897 else 0x322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d7))) else (if page < 24 then (if page < 22 then 0x32ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918 else (if page < 23 then 0x332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac9958 else 0x33ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998)) else (if page < 26 then (if page < 25 then 0x3430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d8 else 0x34b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a19) else (if page < 27 then 0x35306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a59 else 0x35b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a99))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x36306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad9 else (if page < 30 then 0x36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b19 else 0x37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c26d80daf9b5e36ba6d70dad9b5a)) else (if page < 33 then (if page < 32 then 0x37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b else 0x38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df01bdf37bc6f74dee1bdb) else (if page < 34 then 0x38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c else 0x39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c))) else (if page < 38 then (if page < 36 then 0x39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c else (if page < 37 then 0x3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc else 0x3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c)) else (if page < 40 then (if page < 39 then 0x3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e else 0x3bbe7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e) else (if page < 41 then 0x3c447884f101e1f3c3c7874f0e1e1b3c347864f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc87788ef09de0 else 0x3cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e23)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e65 else (if page < 44 then 0x3dca7b90f719ee23dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea5 else 0x3e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f799ef23de27bc0f779eee3dda7bb0f759eea3dd27ba0f739ee6)) else (if page < 47 then (if page < 46 then 0x3ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f27 else 0x3f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f67) else (if page < 48 then 0x3fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa7 else 0x404e8099012a02440468089010a01f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe7))) else (if page < 53 then (if page < 51 then (if page < 50 then 0x40ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028 else 0x4150829d05320a54148828d05120a14140827d04f209d4138826d04d2098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a068) else (if page < 52 then 0x41d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a9 else 0x4250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed41d883ad07520e9)) else (if page < 55 then (if page < 54 then 0x42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a4290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad0952129 else 0x435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a) else (if page < 56 then 0x43d287a10f3a1e643ca87910f1a1e243c287810efa1de43ba87710eda1da43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa else 0x445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea)))))) else (if page < 85 then (if page < 71 then (if page < 64 then (if page < 60 then (if page < 58 then 0x44d289a1133a26644ca8991131a26244c2898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a else (if page < 59 then 0x45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a else 0x45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455c8ab515622ab)) else (if page < 62 then (if page < 61 then 0x465a8cb1195a32a46528ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed else 0x46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a33246628cc1197a32e) else (if page < 63 then 0x475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a39247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e else 0x47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d247a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae))) else (if page < 67 then (if page < 65 then 0x485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba416482a9051209a41248229041207a40e481a9031205a40a48129021203a406480a9011201a402480290011ffa3fe47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f7a3ee else (if page < 66 then 0x48e091bd237246d48d891ad235246948ce9199231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e else 0x496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd2392471)) else (if page < 69 then (if page < 68 then 0x49e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2 else 0x4a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f2) else (if page < 70 then 0x4ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a532 else 0x4b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a572)))) else (if page < 78 then (if page < 74 then (if page < 72 then 0x4be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b4 else (if page < 73 then 0x4c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261f4c3c987530e261b4c34986530c26174c2c9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fd25f94bf097dd2fb25f5 else 0x4cf099dd33b26754ce899c9338a6704cde99b9336a66c4cd699a933426674ccc999533226634cc49985330265f4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c2637)) else (if page < 76 then (if page < 75 then 0x4d729ae135ba6b64d6a9ad1359a6b24d629abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d2679 else 0x4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ee4dda9bb1375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6de4dba9b7136da6da4db29b6136ba6d64daa9b51369a6d24da29b41367a6ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba) else (if page < 77 then 0x4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa else 0x4f069e093c0a7804efe9df93bea77a4ef29de13bb27754ee89dcd3b927714ee09dbd3b7276c4ed69da93b4a7684ece9d993b2a7644ec69d893b0a7604ebe9d793aea75b4eb49d653ac27554ea89d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b))) else (if page < 81 then (if page < 79 then 0x4f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e613cb27954f289e4d3c927914f209e3d3c7278d4f189e293c4a7884f0e9e193c2a784 else (if page < 80 then 0x500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e64fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c6 else 0x508aa111421a8425082a10141fa83e507aa0f141da83a5072a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a5052a0a1413a826504aa091411a8225042a08140fa81e503aa07140da81a5032a06140ba816502aa051409a8125022a041407a80e501aa031405a80a5012a021403a806)) else (if page < 83 then (if page < 82 then 0x511aa231445a88a5112a221443a886510aa211441a8825102a20143fa87e50faa1f143da87a50f2a1e143ba87650eaa1d1439a87250e2a1c1435a86a50d0a19d433286550c8a189430a86050bca17542e285b50b4a16542c285750aca15542a285250a2a141427a84e509aa131425a84a5092a121423a846 else 0x519ea339466a8cc5196a329464a8c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8516ea2d945aa8b45166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c5136a26944ca898512ca255449a8925122a241447a88e) else (if page < 84 then 0x521ea439486a90c5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fc51f6a3e947ca8f851eea3d947aa8f451e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8d0 else 0x529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea499492a9245246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a449488a910))))) else (if page < 99 then (if page < 92 then (if page < 88 then (if page < 86 then 0x531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094c0a98052fea5f94bea97c52f6a5e94bca97852eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950 else (if page < 87 then 0x53b0a75d4eb29d553a8a74d4e929d153a0a73d4e729ca538aa7114e1a9c25382a7014dfa9bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990 else 0x5430a85d50b2a155428a84d5092a115420a83d5072a0d5418a82d5052a095410a81d5032a055408a80d5012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d9)) else (if page < 90 then (if page < 89 then 0x54bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c5474a8e151baa365468a8c9518aa2f545ca8b55162a2b5454a8a55142a27544aa891511aa225440a87d50f2a1d5438a86d50d2a19 else 0x555aaab1555aaaa5552aaa1553aaa65548aa8d5512aa15540aa7d54f2a9d5538aa6d54d2a995530aa5d54b2a955528aa4d5492a8f551aaa2d5432a855508aa0d5412a8054fea9f953eaa7c54f6a9e553c2a7754eca9d553a2a7354e4a9c55382a6f54dca9ad5352a6854cea999532aa6454c6a989530aa60) else (if page < 91 then 0x55deabb9576aaec55d6aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad855aeab5956aaad455a6ab49568aad0559eab39566aacc5596ab29564aac8558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae955caab8556eaad955aaab45566aac95582aae else 0x565eacb9596ab2c5656aca9594ab28564eac99592ab245646ac89590ab20563eac7958eab1c5636ac6958cab18562eac5958aab145626ac49588ab10561eac39586ab0c5616ac29584ab08560eac19582ab045606ac09580ab0055feabf957eaafc55f6abe957caaf855eeabd957aaaf455e6abc9578aaf0))) else (if page < 95 then (if page < 93 then 0x56e2adc15b72b6d56d8adad5b52b6956d0ad9d5b32b6556c8ad8d5b12b6156c0ad7d5af2b5d56b8ad6d5ad2b5956b0ad5d5ab2b5556a8ad4d5a92b5156a0ad3d5a72b4d5698ad2d5a52b495690ad1d5a32b455688ad0d5a12b415680acfd59f2b3d5678aced59d2b38566eacd959aab345666acc9598ab30 else (if page < 94 then 0x5766aec95d8abb0575eaeb95d6abac5756aea95d4aba8574eae995d2aba45746ae895d0aba0573eae795ceab9c5736ae695ccab98572eae595caab945726ae495c8ab90571eae395c6ab8c5716ae295c4ab88570eae195c2ab845704ae055c02b7f56fcadf55be2b7b56f2ade15bbab7656eaadd15b9ab72 else 0x57e6afc95f8abf057deafb95f6abec57d6afa95f4abe857ceaf995f2abe457c6af895f0abe057beaf795eeabdc57b6af695ecabd857aeaf595eaabd457a6af495e8abd0579eaf395e6abcc5796af295e4abc8578eaf195e2abc45786af095e0abc0577eaef95deabbc5776aee95dcabb8576eaed95daabb4)) else (if page < 97 then (if page < 96 then 0x5866b0c9618ac30585eb0b9616ac2c5856b0a9614ac28584eb099612ac245846b089610ac20583eb07960eac1c5836b06960cac18582eb05960aac145826b049608ac10581eb039606ac0c5816b029604ac08580eb019602ac045806b009600ac0057feaff95feabfc57f6afe95fcabf857eeafd95faabf4 else 0x58e8b1cd6392c7158e0b1bd6372c6d58d8b1ad6352c6958d0b19d632ac6458c6b189630ac6058beb17962eac5c58b6b16962cac5858aeb15962aac5458a6b149628ac50589eb139626ac4c5896b129624ac48588eb119622ac445886b109620ac40587eb0f961eac3c5876b0e961cac38586eb0d961aac34) else (if page < 98 then 0x5968b2cd6592cb15960b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5918b22d6452c895910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c75 else 0x59eab3d1679acf259e2b3c1677acee59dab3b1675acea59d2b3a1673ace659cab391671ace259c2b38166facde59bab37166dacda59b2b36166bacd659aab351669acd259a2b341667acce599ab32d6652cc95990b31d6632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb95970b2dd65b2cb5)))) else (if page < 106 then (if page < 102 then (if page < 100 then 0x5a6ab4d1699ad325a62b4c1697ad2e5a5ab4b1695ad2a5a52b4a1693ad265a4ab491691ad225a42b48168fad1e5a3ab47168dad1a5a32b46168bad165a2ab451689ad125a22b441687ad0e5a1ab431685ad0a5a12b421683ad065a0ab411681ad025a02b40167facfe59fab3f167dacfa59f2b3e167bacf6 else (if page < 101 then 0x5aeab5d16b9ad725ae2b5c16b7ad6e5adab5b16b5ad6a5ad2b5a16b3ad665acab5916b1ad625ac2b5816afad5e5abab5716adad5a5ab2b5616abad565aaab5516a9ad525aa2b5416a7ad4e5a9ab5316a5ad4a5a92b5216a3ad465a8ab5116a1ad425a82b50169fad3e5a7ab4f169dad3a5a72b4e169bad36 else 0x5b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d5adaa5b52b6a16d3ada65b4ab6916d1ada25b42b6816cfad9e5b3ab6716cdad9a5b32b6616cbad965b2ab6516c9ad925b22b6416c7ad8e5b1ab6316c5ad8a5b12b6216c3ad865b0ab6116c1ad825b02b6016bfad7e5afab5f16bdad7a5af2b5e16bbad76)) else (if page < 104 then (if page < 103 then 0x5beab7d16f9adf25be2b7c16f7adee5bdab7b16f5adea5bd2b7a16f3ade65bcab7916f1ade25bc2b7816efadde5bbab7716edadda5bb2b7616ebadd65baab7516e9add25ba2b7416e7adce5b9ab7316e5adca5b92b7216e3adc65b8ab7116e1adc25b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb6 else 0x5c6ab8d1719ae325c62b8c1717ae2e5c5ab8b1715ae2a5c52b8a1713ae265c4ab891711ae225c42b88170fae1e5c3ab87170dae1a5c32b86170bae165c2ab851709ae125c22b841707ae0e5c1ab831705ae0a5c12b821703ae065c0ab811701ae025c02b8016ffadfe5bfab7f16fdadfa5bf2b7e16fbadf6) else (if page < 105 then 0x5cecb9d573a2e735ce4b9c57382e6f5cdcb9b57362e6b5cd4b9a57342e675cccb991731ae625cc2b98172fae5e5cbab97172dae5a5cb2b96172bae565caab951729ae525ca2b941727ae4e5c9ab931725ae4a5c92b921723ae465c8ab911721ae425c82b90171fae3e5c7ab8f171dae3a5c72b8e171bae36 else 0x5d6cbad575a2eb35d64bac57582eaf5d5cbab57562eab5d54baa57542ea75d4cba957522ea35d44ba857502e9f5d3cba7574e2e9b5d34ba6574c2e975d2cba5574a2e935d24ba457482e8f5d1cba357462e8b5d14ba257442e875d0cba157422e835d04ba057402e7f5cfcb9f573e2e7b5cf4b9e573c2e77))) else (if page < 110 then (if page < 108 then (if page < 107 then 0x5decbbd577a2ef35de4bbc57782eef5ddcbbb57762eeb5dd4bba57742ee75dccbb957722ee35dc4bb857702edf5dbcbb7576e2edb5db4bb6576c2ed75dacbb5576a2ed35da4bb457682ecf5d9cbb357662ecb5d94bb257642ec75d8cbb157622ec35d84bb057602ebf5d7cbaf575e2ebb5d74bae575c2eb7 else 0x5e6cbcd579a2f335e64bcc57982f2f5e5cbcb57962f2b5e54bca57942f275e4cbc957922f235e44bc857902f1f5e3cbc7578e2f1b5e34bc6578c2f175e2cbc5578a2f135e24bc457882f0f5e1cbc357862f0b5e14bc257842f075e0cbc157822f035e04bc057802eff5dfcbbf577e2efb5df4bbe577c2ef7) else (if page < 109 then 0x5ef0bddd7bb2f755ee8bdcd7b92f715ee0bdbd7b72f6d5ed8bdad7b52f695ed0bd9d7b32f655ec8bd8d7b12f615ec0bd7d7af2f5d5eb8bd6d7ad2f595eb0bd5d7ab2f555ea8bd4d7a92f515ea0bd3d7a72f4d5e98bd297a4af485e8ebd197a22f435e84bd057a02f3f5e7cbcf579e2f3b5e74bce579c2f37 else 0x5f74bee57dc2fb75f6cbed57da2fb35f64bec57d82fae5f5abeb17d5afaa5f52bea17d3afa65f4abe917d1afa25f40be7d7cf2f9d5f38be6d7cd2f995f30be5d7cb2f955f28be4d7c92f915f20be3d7c72f8d5f18be2d7c52f895f10be1d7c32f855f08be0d7c12f815f00bdfd7bf2f7d5ef8bded7bd2f79)) else (if page < 112 then (if page < 111 then 0x7424c9a5bd4b6f063dae5b9cceb8826d10db15bddb1367064e315c6f37416aaee7b9856b99264f0e7adc8db0756f78caa1ccfb73274e0d3e5c04b66e6f8ce8ddad1b555743aea6dca8b8c16a26cc49b383880664ae3d1b38b8d970dade61b3cb21871c4e909a8cb3a6623cbf117e1afc15f80bef57de2fbb else 0x69b6d6cdb8db811728ee30dc33b12360c2db85cf7ba7f67badd69aff38776a3ce49da9eb6147202e7edc2bb1e973f8c31dc34b56a72e0d369c5632d96cdae549b5435926314e139c12b8a9713edbe1bf839fe650ac541c48ba4471c8e571aba31ef6d76e989ab239636fcec2d9c31314d741ad9cd881b05c) else (if page < 113 then 0x66b2df31c35b9c574e2c375c8bb8a46d44e3b1982359b6f24e811cafb6077214c695be8b8e77436deb5d33b84574f0cc45cf93a59636adda5ce1ba0065f4e76999aba496a42dbb1c2cb9d770c8e8ed852b800624cd3c9b333a5f7438db51af4383f66f4ddd581eb28f6af6d7458d834e162c0e8c5a963813 else 0x66a8cd81c7e303e66a4ea619b0b07b64aee1edd2bb53369bcc759bf7ba866b3ae089b3536f2)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12333 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-12333)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 64, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg112 : ∀ i : Fin 64, wantedMask (7168+i.val)=outRhs (7168+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg113 : ∀ i : Fin 20, wantedMask (7232+i.val)=outRhs (7232+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7252) : wantedMask i=outRhs i := by
  by_cases he0_57 : i<3648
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
        · by_cases he49_53 : i<3392
          · by_cases he49_51 : i<3264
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
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
  · by_cases he57_85 : i<5440
    · by_cases he57_71 : i<4544
      · by_cases he57_64 : i<4096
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
        · by_cases he64_67 : i<4288
          · by_cases he64_65 : i<4160
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases he65_66 : i<4224
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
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
      · by_cases he71_78 : i<4992
        · by_cases he71_74 : i<4736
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
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_81 : i<5184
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
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
    · by_cases he85_99 : i<6336
      · by_cases he85_92 : i<5888
        · by_cases he85_88 : i<5632
          · by_cases he85_86 : i<5504
            · have h := outPg85 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_90 : i<5760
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
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
        · by_cases he92_95 : i<6080
          · by_cases he92_93 : i<5952
            · have h := outPg92 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases he93_94 : i<6016
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
      · by_cases he99_106 : i<6784
        · by_cases he99_102 : i<6528
          · by_cases he99_100 : i<6400
            · have h := outPg99 ⟨i-6336,by omega⟩
              rw [show 6336+(i-6336)=i by omega] at h
              exact h
            · by_cases he100_101 : i<6464
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
        · by_cases he106_110 : i<7040
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := outPg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := outPg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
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
