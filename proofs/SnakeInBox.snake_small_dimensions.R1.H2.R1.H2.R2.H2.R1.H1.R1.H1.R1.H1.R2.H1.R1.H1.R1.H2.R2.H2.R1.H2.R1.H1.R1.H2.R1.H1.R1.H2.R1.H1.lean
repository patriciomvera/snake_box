import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x420106040410003f80f203980dd036c0da03600d703580d503500d303480d003380c803180c503100b202bc0ae029c0a502900a2028409a0254094024c091024008a021806f01b806d01b006701900600168057015404f0130045010c04200fc03e00f003b006c01a00640180058014 else 0x79c1e5078c1e207801df07501c9071c1c607081c107001bf06f81bc06e81b606c41af0668199065c1960650192063818d063018b061018205c816e05b016b0598164058415f057815d0568157053414c052c1450510143050414004f813b04b812d04b01270494124048410b0428109) else (if page < 3 then 0xa7829d0a642980a5c2960a542940a4c27009bc26e09a826909a02650990263098825e096425809542520938249091824008ec23908e023408cc23208c022e08a4226089421f086c211083820b081c205080c20108001ff07f81fd07e81f807dc1f407c81f107c01ed07b01eb07a81e9 else 0xf003b80ec83b10ea83a90e283890e203870e183400cf43370c103030c083010c002fe0bf42fc0bec2fa0be42f60bcc2f20bc02ed0bb02ea0ba42d50b482cd0b302cb0b282c90b202c70b182c50b102b60ad02b20ac42b00abc2ae0ab42ab0aa82a70a982a50a902a30a882a10a8029f)) else (if page < 6 then (if page < 5 then 0x11f847d11f047b11e847911e047311c8461117045b11684591160453114844f11284481114443110844010f843d10f043910d843410c842f10b442c10ac40c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fd03f10fc03df0f783da0f643d80f583d00f2c3c80f1c3c40f0c3c1 else 0x150454014fc53e14f453c14ec53a14e453814dc523148851f146450f143450c14285091420507141850514084fc13b84ed13b04ea13a44e8139c4e613904e1132c4c513044bd12f04bb12e84b912e04b612d44b412c84b012b04ab1258494124c490123c48e122c48912204851210483) else (if page < 7 then 0x18fc63218c463018bc62e18b462a18a4628189c6261894618185860d182c60017f45fa17e45f217c45ec17ac5ea17905e3175c5d117345ca17205c517085bf16ec5b516d05b316c85b116b45ac16ac5aa16a05a5166c5991640585160458015fc57815d856d15b056b15a854d1528546 else (if page < 8 then 0x1c4470c1c2c70a1c247081c1c6fd1bc46f01bbc6ee1bb46ec1b9c6e61b946e41b606d51b506cc1b2c6c51af86bb1ae46b71ad46b21ac46ac1aac6aa1aa06a71a8869d1a686991a606961a546891a0c67c19d066e198465b196065519506531948651193464c192c64a19246481904640 else 0x1f507d21f447d01f3c7ce1f347cc1f2c7c81f1c7c61f147c41f0c7be1ef07bb1ee87b91ec87ac1ea07971e507931e487911e3878d1e3078b1e207861e0c7821de47781ddc7761dd07631d8475f1d687591d587431cd47341cc872f1ca87291ca07271c8871c1c647171c547141c4c712)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x23788db23588d523408ce23348cc232c8bb22e48ac22ac8aa22a48992254892224488f2224884220c882220487421cc87221c487021bc850213c848211884520d082b20a08272098824207c80720047fd1ff07fb1fe87f91fe07f71fd87f51fc47ef1fb07e61f887dc1f6c7da1f647d8 else 0x27b09e727909e327889e127809df27749dc276c9d727509d226f89bd26f09b926dc9b226c09aa269499e267099325f897c25e897725cc97225c0964257495a2564958255c955254c951254094f253894d250493e24f493824bc92e24b492c24ac92a24748fa23e08f123c08ef23b88e4) else (if page < 12 then 0x2a10a8029fca7e29f4a7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662994a64298ca622984a60297ca5e2970a5b2968a51293ca4b2928a492918a432904a3f28d4a3228c4a3028bca2c28aca2928a0a272844a0f2838a0c2828a092820a0728189fa27e49ed else (if page < 13 then 0x2c40b0f2c30b0b2c28b062c14b042c00aff2bf8af92be0af72bd0af32bc8af02bbcaee2bb4aea2ba4ae82b9cae42b8cae22b84adc2b58ad52b50ad02b3cace2b34ac92b1cac62b14ac12af8abd2af0ab72ad4ab12abcaab2a8ca9d2a54a932a3ca8e2a34a8c2a2ca8a2a24a882a18a85 else 0x2fbcbed2facbe72f94be12f7cbd92f5cbd52f4cbcd2f2cbc72f14bbc2ee8bb12ebcba32e84b9d2e6cb972e54b8f2e1cb812dfcb7b2de4b752dccb6d2d9cb652d80b5e2d64b572d4cb512d2cb472d14b412cfcb3a2ce4b362cd4b312cc0b2f2cb4b2c2ca8b292ca0b262c94b232c54b11))) else (if page < 16 then (if page < 15 then 0x3398ce5336ccda3360cd63354ccc3320cc73318cc23304cc032fccba32d4caf32b4cac32a4ca73294ca43284c9f325cc953244c8f3234c8131fcc7b31e4c7531ccc6f31b4c69312cc45310cc3f30f4c3930dcc2c30a8c263090c1e305cc153044c0f3024c073014c012ffcbfb2fe4bf3 else 0x35d0d7335c0d6f35b4d6c35a4d683598d593558d553550d533544d4f3538d4b3520d453510d413500d3f34f8d3c34e8d3934dcd3634d4d3134c0d2f34b8d2b34a8d28348cd21347cd1d3470d1b3468d19345cd163454d143448d0e3428d053410d013400cfe33f4cfa33e4cf733acce8) else (if page < 17 then 0x3810e0137f4dfc37ecdfa37dcdf637d4df437bcdea3790de33788de0377cddc376cdda3760dd73754dd43744dd036fcdbe36f4dbc36e8db536ccdad36b0daa36a4da8369cda5368cda23680d9f3678d9a3664d98365cd94364cd923644d8c3628d883618d84360cd8235f4d7c35e4d78 else (if page < 18 then 0x3ad0eb33ac0eae3ab4eaa3aa4ea83a9cea53a90ea23a84e9e3a74e7f39e8e7839d0e7339c8e7139b8e6d39b0e6b3980e5f3978e5a3964e58395ce4a3924e483910e433908e4138f0e3938dce3638cce3138c0e2d38b0e2b38a8e25387ce1d3864e18385ce16384ce123844e10382ce05 else 0x3d7cf5d3d70f583d4cf4e3d34f4a3d24f443d0cf403cfcf3d3cf0f3b3ce4f383cd8f273c98f253c90f223c80f1f3c74f1a3c5cf163c54f113c34f083c1cf043c0cf013c00efd3bf0efa3bb8eeb3ba4ee83b70edb3b64ed73b58ed43b30ecb3b28ec93b20ec63b14ec43b08ec13ad8eb5))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x41a906941a1066417d05e4169028409d026408d00e403500a4025005401100340050003ff8ffd3ff0ffa3fe4ff73facfe63f8cfdf3f78fdb3f68fd43f4cfc53f08fc03efcfbb3edcfb33ec8faf3eb8fa83e9cf943e48f913e18f843e08f7f3df8f7d3decf7a3de0f773dd0f733dc4f63 else 0x457915c45691584549150453d14d452d149450d14144fd13b44d113144bd12d4491123445d116442910843f90fd43c90f043990e443710da433d0cd43190c5430d0c142f50ba42e10b342b50a942990a542890a0425d0934249091421d086421508141fd07e41f507c41e907341b506b) else (if page < 22 then 0x49a9264498525e4961250492924248fd23948d9222488521c48652124845210482d20848011fe47f11fa47c51ef47b11eb47a11df47751db47451cf47391c5470d1c246dd1b546cd1a746991a5468d1a04665197465918b462518845f917d45ed17a45e517545b916c45ad16a4585160 else (if page < 23 then 0x4cc132c4cad3294ca13224c8131f4c753184c593124c293094c213044bfd2fc4be92f84bdd2f64bbd2eb4ba52e74b952e34b6d2d94b5d2d44b4d2cb4b212c64b112c34b012b94ad92b44ac92ae4a9d2a44a8d2a24a8129a4a612974a552924a352874a1928549fd27c49dd27549c926e else 0x50f143b50e942e50b142b50a942450214075019405501140350094014ff93fd4ff13fb4fe93f94fe13f74fc93a84e9139d4e5d3934e4538d4e253884e093804dfd37b4ddd3744dcd3724dbd36a4d9d3664d913634d8935c4d613564d513524d2d3494d213474d1533f4ced3394cdd334))) else (if page < 26 then (if page < 25 then 0x52b54ac52a94a952954a4528d4a252854a0527d49e527549b526949852594945249490523d48c522d48a52214875219485521148251fd47d51f147b51e947951e147751d947551b546c51ad4675199465519146351894615181455513d44e513544c512144751194455111443510943d else 0x557155b5569557554154f5539543550153f54f953b54d953354b952c54ad52a54a1527549952554915225485520547d51e547551c546d51a5465518545d512543d50d5431507540d4fb53d54e253854e0537d4d753594d553514cb53254c452fd4b952d94b552d14b352c94b152c14ae) else (if page < 27 then 0x5a196855a116825a0567f59e167659d567459cd67059bd66e59b566c59ad66959a1665598d660597d65259296495915644590963958e163658d563458c962d58ad629589d624588961f585961458495ec57595cf57295b756d15b056b95ac56a559c561558055f557455a95675589560 else (if page < 28 then 0x5ded7795dd57715dc176d5db176a5da57685d997655d917615d8175e5d717595d4d7525d397465d157445cfd73c5ced7315cb572b5ca17215c8171e5c617095c016ff5bf16f55bb56e75b956e45b296c15ae96b85add6b65ad16b35ac56b05ab56ac5aad6aa5aa569a5a5d6905a2d689 else 0x627589a62598956251893624588e622187d61e587761cd85f6165858611d843610584060f5822607581a606580b60057fc5fe97f95fd17f25fbd7ee5fb17ea5fa17e75f857de5f717d95f597d15f1d7c15f017bf5ef97b95edd7b65ed57b25ec579a5e517915e4178e5e0d77e5df577c)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x67859e067759d7672d9ca670d9bd66e59b266b59ac66a19a3668999a6665995664d992663d98b65e597765d997465cd97065a59666591962657595a6565956654d951650594064dd930649992564919226479914640d8fd63bd8eb63a18e563498c162f58bc62ed8b662c58af62a18a3 else 0x6c19b056c09afe6bf5afa6be5aed6b81adc6b69ad06b2dac56af9ab86adda9b6a5da956a1da8569f5a7669cda7269c5a6969a1a646965a586941a4e6911a4368f5a3c68eda3868d1a28688da20687da176829a096815a0367f99fd67f19fb67e19f567d19f367bd9ee67b59e8678d9e2) else (if page < 32 then 0x7065c177059c137049c117035bf46fc1bec6fa9be26f6dbda6f65bd86f4dbc86f15bc36f01bbb6ee9bb36ec9bb16ebdbae6ea1b9e6e49b8d6df5b7a6dcdb716db9b686d81b5f6d75b586d5db566d55b546d2db456cf5b3c6cedb386cd5b336cadb2a6c91b236c89b1d6c71b1a6c51b12 else (if page < 33 then 0x7801def77a9de87799de37789de17775dd97755dac76a5d9d7625d8775f1d657535d497501d2c7465d147411cf773c9cec73a5ce17349cc972d5cb372a5c9e726dc977231c86720dc7e71e1c7771d1c737175c5c716dc5a7165c55710dc3d70edc3a70c9c3170c1c2f70a5c227075c1a else 0x803200b7f81fa97e71f8e7e2df887e15f837db9f5e7d41f2c7ca5f197c45ec17ad5eb47a91e987a55e917a29e8279f5e7b79e5e7779cde7179c1e6d7985e607961e527941e4c792de447909e3b78e9e3778d9e3378bde2e78b5e2b78a1e21786de187859e127835e0a7825e08780de02))) else (if page < 36 then (if page < 35 then 0x8b422cf8b362cc8b262c48b022b98ad62b18aa229a89da2758932249891e24688e6231886221188021f987521cb872a1c086a6194864217485ce17085be1668596164856212783860e083420cb82ce0a681e207781ba069816e058814603a80aa029809a022808601d8072019805e015 else 0x8cfe33e8cea3398ce23368cd23328cc63308cbe32e8cb632c8ca63278c8a3218c7e31e8c7631b8c6a3198c5e3148c4e3108c3e30e8c3230b8c2a3088c123028c063008bfe2fe8bea2f98bde2f68bd62f48bca2f18bc22ef8bae2ea8ba62e68b962e48b822df8b6a2d98b5e2d68b522d2) else (if page < 37 then 0x8e9a3a48e8e3a28e7a39d8e6a3998e563928e463908e3e38d8e2e3898e223878e1a3858e123838e0a3818dfe37d8df237a8de23778dda3758dd23728dc63708dbe36b8daa3698da23658d8235d8d7235b8d6a3598d623578d5a3538d4a3518d4234e8d3234b8d263468d163428d06340 else (if page < 38 then 0x90224079016404900e40190023ff8ffa3f98fe23f78fda3f58fd23f28fc23ef8fba3ea8fa63e78f923e38f8a3e18f823df8f7a3dd8f723d88f5e3d48f4e3d18f423cf8f3a3cd8f2a3c98f1e3c68f163c48f0e3c08efa3bd8ef23bb8ee63b88eda3b58ece3b28ec63b08eba3ad8ea63a8 else 0x922e48891224259092423908241f907a41d907241b906a41990624169056414904e411904240e903640c902e40a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2458 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 26, refAt (2432+i.val)<9356 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2458) : refAt i<9356 := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := inPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4302, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2458) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4302, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 235808949637424741 309836864200180798 293370586781260102 161505388250858566) (.w4 53272246844988702 52990265231214054 227083912666088926 214982081987680554)) (.seq (.w4 150105840975783527 101410433577847310 304488835355319750 105770916425177310) (.w4 302520752673463582 95211979838394862 91832832551619406 85225158511101434))) (.seq (.seq (.w4 130259509811545570 182469424481376566 21181800828344286 257481367559277530) (.w4 54820127293376542 19220482474349490 14848717941838446 227084866218038194)) (.seq (.w4 150069205887162334 175579300372873290 27092531308862614 39627337515728902) (.w4 298724594225579114 256222426842077186 325602993376266966 345867791467348390)))) (.seq (.seq (.seq (.w4 38493857245498658 71994392904074 302524351670584806 130257474116327766) (.w4 11612442713202834 262274821804592166 228068370708896042 227649830441129946)) (.seq (.w4 105774631552488514 28931751503963702 166566049595462494 244814697408176134) (.w4 150945128872877626 10485284443328518 341080500642840886 345758793817720418))) (.seq (.seq (.w4 344315427084243137 35817693068330054 30901755282918386 272963994455447882) (.w4 214985745706983698 344359858699049282 233696074836018549 34552571746001154)) (.seq (.w4 70375219987266 324330716624392198 238059998031714698 341080595321392030) (.seq (.w4 64530769180039254 90184299594582530 300976638648717101 28924803292926814) (.w4 228075332669866490 105767489033803734 13309534777448710 39905677179945490)))))) (.seq (.seq (.seq (.seq (.w4 214842714791018510 144333237323243926 65656315808032222 225394336767218526) (.w4 28930737874114834 136736406374776998 90002210221401682 34694249748562078)) (.seq (.w4 319834702150176774 70512631546950 150941894995551206 54827759625112066) (.w4 39902713839946158 322509044864982606 302524218760831846 227367968905566546))) (.seq (.seq (.w4 107037811510810946 57501776246154718 74944333948978930 226664689334683098) (.w4 287009474989724738 343752498701074742 281546408673738762 107455681643880706)) (.seq (.w4 215966634655816610 219346065331005026 89308448506979894 228207458767931990) (.w4 345763385249437994 297315337968616565 71436079793274 40751008375308302)))) (.seq (.seq (.seq (.w4 214837071162704298 107882240735910206 274550598424011158 345163232418926689) (.w4 137573418241820182 238066178293829306 10485284650426510 101825327329771830)) (.seq (.w4 107737852611199530 44403100951446754 39476876221154382 274515070532519018) (.w4 227367968979884242 344183936838474054 228207458767939134 19498702869698858))) (.seq (.seq (.w4 343755585702700642 98735940377840254 253123968556796286 343793090511575126) (.w4 139550168346076161 341510006057934030 344176794106134838 64530979614959166)) (.seq (.w4 226664689335207402 281514433701680194 253123968536349430 152597635946846294) (.seq (.w4 157276421778375046 32724723802246098 238061934790124858 98734226681700494) (.w4 44551040819858438 318850621787013526 213997941871021962 228075650485128890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 341080569564043590 101826414266754614 52708476508636650 182473070910047702) (.w4 83535594884536286 33144423957730190 105910043351917990 87188547151011386)) (.seq (.w4 119138688522325806 11329700682334526 105774631451956290 53270894157440566) (.w4 53834410787276262 71543448864246 14848717728194842 258787999728214422))) (.seq (.seq (.w4 150943617044388565 7673828903817222 340663420965429214 70486891633850) (.w4 29907169420714266 228074332186285002 344183936838211906 53130027552810558)) (.seq (.w4 214982082098960726 220052646430352994 90283629291178882 293374804328516502) (.w4 27099540707803890 34833088901349386 85507093276196870 248895160863099886)))) (.seq (.seq (.seq (.w4 214137047220558874 258752415925082058 219209047178418486 89308448392419418) (.w4 228207458767931814 345728200877349162 165024521407339707 108306214179113286)) (.seq (.w4 293230910076822682 273671319675014134 13873163368340486 351845904483566) (.w4 298716532399211506 294500017194735618 227367968987358814 227931314008037698))) (.seq (.seq (.w4 57501776243264506 228207458767932238 345728200877349162 114462466743534122) (.w4 53271791621709746 182473070910047718 103653247283730398 90291781155888382)) (.seq (.w4 11329687924574954 107034152198543670 53130027597768158 214982082098960726) (.seq (.w4 49057246632581022 273673892354786154 249880752792996870 3448637589357646) (.w4 34974328861163530 253123968556802306 227931314008037674 219346065330998266)))))) (.seq (.seq (.seq (.seq (.w4 258746467295897150 2893087004269574 3167154087331370 211451987172558) (.w4 29907573398250810 212731252991660466 258746467429324750 107037802920355426)) (.seq (.w4 298690686643801022 312508767667166454 30902090028351490 343195510305785586) (.w4 121812047876524274 11329700682337342 341080595332664226 221598870169917530))) (.seq (.seq (.w4 221460950072629334 320814821167441506 122906715904082938 293367296925443058) (.w4 252420350035821638 312509218596390698 110269039951023102 318849870421491726)) (.seq (.w4 214842736180010170 219349784667035966 182613550691198518 221598870049593666) (.seq (.w4 221460950072629334 261845989640218210 244816655673396162 122935869221706238) (.w4 10907475425299846 122908103175897410 121810956954835670 287037472614714306))))) (.seq (.seq (.seq (.w4 297879224510391610 33426328211490546 312507595090100334 345300284626379034) (.w4 258749804411683238 341084250351147306 227507722966997082 219205400774252510)) (.seq (.w4 345728398596708710 344738047573662907 303222215149295618 234118712451209902) (.w4 122232181578074354 227367968916704330 214983456447468610 228775476939529214))) (.seq (.seq (.w4 98454464336730262 92966648291462142 239466453541390886 83112940849530666) (.w4 219342646430472878 322894317592844350 53271568437544858 234118729640248826)) (.seq (.w4 123360100119021810 10907475640654510 219346292744192322 218501614634214966) (.seq (.w4 240352342054348386 39900437532186625 129239507854628826 329681270995756570) (.w4 10907475640654510 240344461068140866 0 0))))))))
def a0 : List (Nat × Nat) := [(2457,191585055279246252756465735398957830630198021265629216),(2447,510093259611090466574271258671),(1950,38882515334657525072900806567325458466),(2442,44763773249298682739888769913229061286289075363868),(701,666993653139637936903079395808211570344042),(1044,2832518628076969214966496005296774832325902352),(2456,34064753503861442523526925894648602671),(1838,34064753459294694009051148205534224431),(1701,158978468159279090945622050),(1707,3230655514662120880606516581422393725027597233074007916591)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19502688653220501 221596748370353338 226664285880785046 344461984423156034) (.w4 182192175675778659 10495369125501198 53272208414277942 182473070910047718)) (.seq (.w4 25263759236241374 30330335386076474 261280540892664882 211117065045286) (.w4 38633624090247170 107601474518189126 94231726430821230 294500072983696442))) (.seq (.seq (.w4 227368346862819286 341080595333847370 53130027592911806 214982082098960726) (.w4 344184040027399662 94513034096843631 94232280481597938 162906655926590370)) (.seq (.w4 107882824840581642 219346065330998242 100567486337852982 53130027585964922) (.w4 214982082098960726 255375197261175663 322645775248591774 38494935045964854)))) (.seq (.seq (.seq (.w4 261279999682749754 54818164701073414 119139723697654190 272967237265462330) (.w4 214561261273948338 107882236440942914 52709417374649314 53271770103612886)) (.seq (.w4 182473070910047718 318840794905253854 344184040027399662 27943621248392046) (.w4 251993941104338350 253123968484575730 328697362745332138 492652080077678))) (.seq (.seq (.w4 214564727327761358 105630178921358814 86212262525609526 226664689335207402) (.w4 142049737429685314 72153546425182 241295770392137386 108304534813351938)) (.seq (.w4 227649804681284114 19495369905609038 151370665719667311 182294431406692614) (.seq (.w4 45256622373406002 106750362048336738 29907169401963238 214702428205813554) (.w4 100563891341563866 52708476508636650 225820187256096214 321655531796470591)))))) (.seq (.seq (.seq (.seq (.w4 252979971331526554 54818946335572818 255513263181466030 105771139647868942) (.w4 245344035833842194 27233891597884134 302523106265333774 238060869835100714)) (.seq (.w4 225397974854209350 341509963102231578 11329700682334526 219201930417736610) (.w4 57501814901122614 101825542124276522 226664689335207402 341640848035746882))) (.seq (.seq (.w4 242986574366415471 493867593434334 341640848057246566 227931309701142482) (.w4 345732143585764830 277185225934415343 10910520567859630 109008994277228866)) (.seq (.w4 28787338395321462 42583323087274482 107884237712466926 40603334572182498) (.w4 105626360530535574 214983456447463850 277186200706288426 108025559337207538)))) (.seq (.seq (.seq (.w4 318840794938546178 221598870049200750 227368170782136406 226668237132994522) (.w4 341087806693641870 8375037015598574 76993767079962 311529746957804858)) (.seq (.w4 323488868667302898 218357505487864982 110268391210817594 228072046993284686) (.w4 214983456447463850 62566272625477418 216246447536408042 238067191801906286))) (.seq (.seq (.w4 219205400774252498 214842714700323174 80719866937415770 341087729384230542) (.w4 38499366399092278 237785867248795650 56789563188120998 25125320361313862)) (.seq (.w4 256779440918954922 105905546267135438 322502830145211362 272963723823090094) (.seq (.w4 227652617663610998 228071660654236742 323530710409878126 128846083295880505) (.w4 277186200911283350 70581604962601362 216246447536408042 238067191801906286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214842323863146126 344180221797144894 219205400774256226 341647011434404198) (.w4 345441735015441387 214839072449304578 122196586009532734 103660322154159814)) (.seq (.w4 244249913287711586 242985182818534630 312514488512611510 11199052381488278) (.w4 104779405835567402 19499450024534886 221596748370355178 341646916827551894))) (.seq (.seq (.w4 214842693219460706 341080595333454142 228779290868389974 144301661918009706) (.w4 225397974750796614 182187142063760879 98702036975163662 294500790234319486)) (.seq (.w4 93100917505467370 226664689335207402 56762265435575362 236372247450682882) (.w4 220615313748728750 259029175104244722 106890575550941982 341645692646399258)))) (.seq (.seq (.seq (.w4 237359325577420078 225397970496328762 227505420825731250 100558690137217114) (.w4 88736607807802190 52567060456606270 214982082098960726 339501251094455274)) (.seq (.w4 251993730738749990 94224661217877446 162908498467560354 215968215168389642) (.w4 86211583821027278 228207458767932202 214982082087688490 237397911546959958))) (.seq (.seq (.w4 218076455551968789 33259594428389438 323767332843357110 127582284967510834) (.w4 233134911565662510 107033280201951422 106615315569255902 94513028704733918)) (.seq (.w4 219342169769057982 106611523113261118 120543310434835375 101401500036565702) (.seq (.w4 230464674708003850 67772893922918654 323768200505655298 223987464456440374) (.w4 220046956547214398 83108010267318398 32299839858608026 304633408251562946)))))) (.seq (.seq (.seq (.seq (.w4 101831593749579966 249318086340447018 80715937037749146 219342642135501782) (.w4 293367649024674750 182613653770541118 94227745121179970 52004097748700814)) (.seq (.w4 52146531848883238 344183936948176338 312510571545664815 62559456448547630) (.w4 277184976628025082 128250110474393690 65093637539693242 90707005832759050))) (.seq (.seq (.w4 239647417847188902 230605631110056769 73120918633388430 24984819161565870) (.w4 107033344651625138 101826203543603630 110269791592057758 326168945530669239)) (.seq (.w4 78463282277453262 52708777168537718 223991205372955190 214982082087688490) (.seq (.w4 228912748281403482 94230511083395130 69033892067083798 36663280788147154) (.w4 108023712729861106 214555316980615002 13866639169755466 272963723807884214))))) (.seq (.seq (.seq (.w4 27945490326814830 293371295332502918 221598869877233962 14854563365591126) (.w4 182613838495419982 11617802984036674 52004097576213082 107885788487683110)) (.seq (.w4 86212120792860114 4574145762133802 66259124260244834 18648544272261573) (.w4 492592148709754 298716386366004098 107594975965421826 103660184707209830))) (.seq (.seq (.w4 54115288754882362 124349407248582490 239608805905728410 214556454977341842) (.w4 105771174115350490 6403781293706170 110269495097361478 298152371231858254)) (.seq (.w4 131100043565531930 252132123280220306 221457419600599194 227650908386165158) (.seq (.w4 228071660654236742 52285568430440778 107885796858725830 344183936948176338) (.w4 27098548839160475 215716474051167294 0 0))))))))
def a1 : List (Nat × Nat) := [(977,1257820529721432227846065209372),(1691,344405636362829668164590546149419591933985),(293,326710122474799441520992884622093214679074),(2456,507604382325580251748595408943),(2427,1257820531012848436440147558428),(2298,23386869869012729522558373365895570261084625305673),(1686,12856975717426763703341168358450451253260608224407540745117743),(2412,2854822090882096610986810294182782067337461788),(1771,90724983353229668855217753041822441610),(1867,507611939366331440193186832431),(715,348491518001368829643912729921349768790140),(470,46527848007155136051560901715245137949),(1702,1356844246482290574605272227887),(1532,47776760006317950024982789184103064504065098752011)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216252267126916201 239607199861115902 27945490326815814 29907169488342406) (.w4 131104665081679438 237360532448678982 52426310041280658 345724979530367306)) (.seq (.w4 226664285879605606 227649830441129946 219209047067138378 314593984172988506) (.w4 71281438565198 272963371588326342 229613558270067238 54966783458610486))) (.seq (.seq (.w4 215120478831057234 302521877884377078 86204552950388734 182473117991634410) (.w4 219206362691737566 341082815851465326 219349887635233078 102923994232723754)) (.seq (.w4 254954749894265510 178105754769367654 3870283102233338 89587101587938894) (.w4 228074752988356362 107034152198674386 216111645604517878 93101003294185794)))) (.seq (.seq (.seq (.w4 228207458767931794 219206362812322882 227085450283649646 344180445022063626) (.w4 344464707362554166 633448908957150 26110435510263374 251993657784339382)) (.seq (.w4 98730176416648158 268184288543443422 182046941306358398 109424984235252214) (.w4 318000755143025254 253123968536349294 214561261203690510 219346065331001670))) (.seq (.seq (.w4 217657112274216502 344461597953690634 93100573797456194 228207458767931794) (.w4 318038100043438378 83116011906604469 53272410254018222 280421058357560806)) (.seq (.w4 53411511148157014 214982082098960726 261845303289356903 107603295444992630) (.seq (.w4 22730124734570946 70753148536214 26810506564665366 26389110168290062) (.w4 177541254266945958 11193215328789094 107881841189519658 344176751463566306)))))) (.seq (.seq (.seq (.seq (.w4 108444881442379810 62564756589846934 226664689335207402 19493742212748354) (.w4 109151627016477174 5182614841004022 265361691833337053 227643907505325286)) (.seq (.w4 341080595333847370 24277900735514066 260577583713291178 175720896931629086) (.w4 108300785357359406 49329831881280514 22871360170165334 33988109880721426))) (.seq (.seq (.w4 227080940367446978 107882240736041286 217372274455415778 19493742215370794) (.w4 80575543148878326 104640305008117691 175713277774168703 107031858714840018)) (.seq (.w4 43841224454078587 492600578081878 227790572044223430 4266911596353870) (.w4 61433681173093058 221030963559995830 108444928703928542 91832832551618290)))) (.seq (.seq (.seq (.w4 58900277456865394 52990265068298066 182473070910047710 227084522472806366) (.w4 175713277774168187 263113804959914562 4299307424226638 22457230822542290)) (.seq (.w4 107877408712627026 105626712996252642 53130027594090454 53692994703394646) (.w4 107180206662682066 228207450177735030 54961320150111298 341788126853005458))) (.seq (.seq (.w4 80579129229255502 344461932813297206 43841224639416251 39337500268889142) (.w4 4433357585448974 227082061432954446 227931314008037714 216111645719464954)) (.seq (.w4 52431657427215934 69630029426262570 60175801356460493 69597950048014510) (.seq (.w4 107878538556016882 105770912228248546 95211331187451446 53553309460661738) (.w4 182473070910047726 341788126607906782 227084324872069966 71185926563390))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28077582066582254 5139042351645522 302521877884377398 227508710809737214) (.w4 316272478842716714 52435226349601078 97610236756075342 136306098155100718)) (.seq (.w4 10485284389720238 108444928688458658 228207458767931122 233841897634863402) (.w4 54960864979527154 143766087012124946 344461932684186658 99715489279150011))) (.seq (.seq (.w4 343479519135079878 143765837667174330 53272208197621730 182473070910047718) (.w4 341788126607906782 5142452478092110 69640376027126070 42011499669816541)) (.seq (.w4 33566923912577038 227931309701142482 181202632473354203 32722344641893202) (.w4 6966808735980918 343333687749059038 10916769797186314 10062895798618042)))) (.seq (.seq (.seq (.w4 181343129548161026 107037794330411154 215831441833797086 216111645502806058) (.w4 53130027592915266 214982082098960726 341788126577231314 137395131167744846)) (.seq (.w4 10494561730109362 53130027580197266 85504584908347734 248897132431088666) (.w4 69636789612907530 314759407770600353 272960901987762294 25828904812486810))) (.seq (.seq (.w4 295205675853613974 107037807216232950 217797905597139902 227508710690202006) (.w4 28077933479299454 18226323253039058 70675839385970 217797905461609078)) (.seq (.w4 98727943014517226 85504610594524086 106900625835887190 341080058352312214) (.seq (.w4 228207458767932030 52428006705009730 248900937803696874 226664418803777682) (.w4 318006785484721122 10916807381591614 317997955134985246 284504095057679391)))))) (.seq (.seq (.seq (.seq (.w4 86204436874072074 316980418223737350 232719914663347026 29907503545027078) (.w4 88878908831371218 69605169993943538 217797905597139962 90285729530579754)) (.seq (.w4 94508051764808438 219206362703661438 53271980781672950 214982082100397542) (.w4 18225902031536414 181210058254779130 5144514062123562 215827855642004490))) (.seq (.seq (.w4 105633189538113086 243794639456249398 117167144047550566 178387500471749086) (.w4 343612701691028218 345440167347553018 98730176415470622 98307890925210238)) (.seq (.w4 5144643055454590 52425309583645174 89300777562612558 226664689335207402) (.seq (.w4 341082871666251730 344176751350192214 108444877145708514 214987025596490134) (.w4 343192120525822274 130400200015815422 130825925972138294 315227301793964878))))) (.seq (.seq (.seq (.w4 258467766827158885 633445430795854 251147235564912654 128430287784709106) (.w4 83108010225372586 226667262291412458 219342642136422738 214983108666788798)) (.seq (.w4 130399946806073666 233835931804178742 341087007629583858 344175986935277118) (.w4 93381911315785263 94507313194410970 218360799835916674 233842266953553986))) (.seq (.seq (.w4 341087007629583858 343937740585903678 74803978686762449 127725938822286290) (.w4 65235508792598339 272961241383772522 4855570055897538 211121265247622)) (.seq (.w4 251147226974848078 240178314326117362 53271924687046106 343895057416919262) (.seq (.w4 214701998691649778 344180221691631942 302518540694788130 218079681221433342) (.w4 10495875160126 0 0 0))))))))
def a2 : List (Nat × Nat) := [(2447,61963425513793315832078383),(2201,859451978956478202499030982922344216470883670428998862322583355334686),(157,10466032874649816685087591370194976),(2235,53340141426125058959488363128424890400),(2038,53340141693521014545395658836911980588),(2259,61963425657908503907934255),(2239,507604383395414833635407552545),(2000,8843596104938365166864441146769433),(2443,104912466665479720811901929919338157377247525813562560070623166492)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227083916961719853 341081295519554038 318006866984903422 26388281239053871) (.w4 29907573135311478 217797905717071442 227508710690202006 315192014146830890)) (.seq (.w4 343936941967740298 343472913475380009 121958652559429270 130399848139266346) (.w4 341788126607907126 344465411899068038 131240824107213567 128423836468055598))) (.seq (.seq (.w4 106892645946295202 53271559650216126 128988371332570030 286893372184797946) (.w4 316311514518333018 341788126852612406 130819474762301994 302524935901747266)) (.seq (.w4 344461589283280938 226664285879339962 341080569563650358 30611144629986871) (.w4 175571036939946946 287878534846947910 54678204372813486 136169045486412078)))) (.seq (.seq (.seq (.w4 161501518595428522 227505420755473102 53271108643261410 226665728880346598) (.w4 331904695120368706 299279323545273782 16511601475264770 212731252879982650)) (.seq (.w4 298856123110201282 38492882033770502 214561231236570358 182473070941768698) (.w4 54686565832431582 11339871464265858 331657960093221194 271130773505090723))) (.seq (.seq (.w4 227084887569277230 214982082098961694 55382729543557967 19919450718670030) (.w4 344464707535047618 341084245943589174 53130027559364150 214982082098960726)) (.seq (.w4 11191884069273930 329997423434858794 271139891727500517 227084234705539058) (.seq (.w4 214982082098961694 14576417083663935 118294439572480406 227085106604872626) (.w4 81981496179628354 226664689335207402 109145120022926402 271130773505090751)))))) (.seq (.seq (.seq (.seq (.w4 227083397164900654 214982082098961694 55381853135873171 166989541921854010) (.w4 331932598267478594 318006407618692626 344180458009994430 228207458767930978)) (.seq (.w4 104785620813027626 11188984668815682 44096089169536574 146023418701481398) (.w4 262271239619678314 318038100043438378 16827203176440773 39485985848755590))) (.seq (.seq (.w4 44261942235431894 11337642105439462 83676104726774090 250730886002971274) (.w4 329406212637009074 318004912949765310 227090449701080098 219209047066348538)) (.seq (.w4 81981556267755062 53553309460661738 11332565628290542 262264651010867498) (.seq (.w4 109148482952042794 72834178099618979 172055189574190630 227505420755474398) (.w4 73121928006116175 55389764477456118 220472471972939674 227081773830709314))))) (.seq (.seq (.seq (.w4 62559967704324182 53130027559356098 88314378162341710 262271273889367538) (.w4 105630045743159594 260831851058890266 298865189770560582 330948444380826618)) (.seq (.w4 318006407415402550 53271108796491330 226665728880346598 97154568838648898) (.w4 264236522193618582 310820583641522158 220050259469865854 56648280125147454))) (.seq (.seq (.w4 80520186889814 298856913420093462 118294439672091674 227084866101515034) (.w4 57497957903833410 97322904572987122 53834891811030490 107180206888781302)) (.seq (.w4 105625097820244342 53272294095653746 182473070910047718 344599032432105438) (.seq (.w4 11329687798481214 54968398376536994 260866007021102242 27373460848837606) (.w4 214420102744972174 262267601854080146 97220980813928746 166422700625697609))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106892662929429386 55382424600905302 107037802808678366 150663649610237538) (.w4 28077131185068342 162205223272653102 227081614955842250 262271273889105386)) (.seq (.w4 344602300970506538 10485297227703458 341087806469243202 143632659371697731) (.w4 341084233279803246 182473070941765962 309981152790288350 112101938833072650))) (.seq (.seq (.w4 72275394188485222 91832832551618766 262271273889629690 109289220440398122) (.w4 141238687737619051 227089569214172990 53130027703539798 88314412523129394)) (.seq (.w4 262271273889367538 109289220440398122 150098754289574507 64535068500888866) (.w4 226664689335207402 43252119388492866 216244454417564998 227081279864900614)))) (.seq (.seq (.seq (.w4 227931309712807898 170647411134465231 60313068509534686 182469424481377394) (.w4 53130027559360478 66077855002199942 170508490156738042 263254730347878710)) (.seq (.w4 298717692036717286 283381983092868762 219201930439367214 88314378162341546) (.w4 109148886558770674 298856058716226630 214982082098961694 285035709895216886))) (.seq (.seq (.w4 310823946602611602 134766678557923438 20346825750024954 44131375269743554) (.w4 298856058674414214 64530047577430326 109283001207293418 104779414516998762)) (.seq (.w4 344878892499930082 344173873527596194 344603744170747358 53411511148157014) (.seq (.w4 214982082098960726 155306041358719455 64538641964931550 226664689335207402) (.w4 344605809989063746 306739728979892703 231162568061814646 107460891625462198)))))) (.seq (.seq (.seq (.seq (.w4 214982081987680554 227084436575554590 242287620080050703 59470704970630130) (.w4 235814309871160318 310823276656401366 147433052509902958 44122716615672386)) (.seq (.w4 298858279168181318 146019694809911418 57497953616206302 60026160183314162) (.w4 88314378162341766 11195594663462386 214982082098961694 11614173825141794))) (.seq (.seq (.w4 54961281394871202 10495012754237002 310019911648477506 222724713986328965) (.w4 226665544067784770 214982082087685094 86203418934445810 61011523406628378)) (.seq (.w4 231029522902229710 69461602207211382 105905580717181090 100980494462944462) (.seq (.w4 83676994549653566 115760005392047962 309977777780362322 227649817395668554) (.w4 219209047066348538 103373839443630170 53272246833186602 52567060421871078))))) (.seq (.seq (.seq (.w4 88314412523129394 11332565465499122 262264651010867498 52990265068298066) (.w4 182473070910047710 109292729360390110 72841070449632834 137293729968227878)) (.seq (.w4 329969557965179998 344180470687406390 228207458767931178 104785620813027626) (.w4 290949643436884290 223989070908951490 280563479501283226 33426328319894734))) (.seq (.seq (.w4 334041276895527326 55385615525019650 181068011079666170 341362388065652510) (.w4 169382495879107354 107037802808678710 62568317120751070 53271246084048902)) (.seq (.w4 53692994718074342 228207450177735030 11611162774932386 182473070941765950) (.seq (.w4 166251684976203742 28645445509914710 241159001586999878 136453797547542834) (.w4 268669434 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2445,7563894706691763609647),(2447,2676369850558973997858203566307763763431350300),(2259,4616580961399497221656506103602169744686563344),(2351,18819119661578182759161813773437036815107689398296),(2340,2698669227482909033063579512382140825819750434),(690,18819119660215225278386064166730011859393706532929),(2450,2843671718116028700933772839478971345326555152),(307,61149355901361741981218679005450190882),(493,27520352797352495230250492998132199747477961168896156943065134),(2344,280426735096357154429243933794689821712412),(1286,190084184051250422119506769702852049216734598856450076),(2049,231841743771306395130430149008053020785034311718969885070810168724361988649864028127106569611768800264196)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60170540022960853 107178527512536570 54678483526818114 30188636090048519) (.w4 166990246395708182 227508710770678070 235982028153201223 235951431003214697)) (.seq (.w4 28640927445329475 106892663199960026 250725006143330286 345443444409703142) (.w4 495882169811718 72979695639927546 227790572224187330 219209047067138382))) (.seq (.seq (.w4 53130027559356146 11188984756640086 33432096580773026 298856058711114822) (.w4 214982082098961694 54117684508722726 331763961946515010 344598997997388566)) (.seq (.w4 36528772050130926 493846355313414 227087245389011706 227790572212787154) (.w4 104789469034256718 214985745505386826 54118573599201602 344596347994836714)))) (.seq (.seq (.seq (.w4 57075771103971646 55389661386055450 38492980859052614 227089057824441270) (.w4 57501767547554790 53130027559356146 11611188631771478 182473070941765950)) (.seq (.w4 290948995194361822 83246230951625658 334048990905438570 55381049951980026) (.w4 158827197093052982 214420102740250942 107178527580955206 72270609703963618))) (.seq (.seq (.w4 53130027563550506 228207450177735030 104785620813027626 329959382909780266) (.w4 44122522496763410 169808900082302978 226665728879301122 287993507831813186)) (.seq (.w4 219346065088645858 14567125976189434 215548923220525914 107460466181216814) (.seq (.w4 233562935321103362 44122076650603490 74902082618438 298858799170263702) (.w4 150522787526287766 54685316899213366 227649830429333814 62561105878653258)))))) (.seq (.seq (.seq (.seq (.w4 104786024419493354 226665728678232362 308717750458455106 341087806382478362) (.w4 30188635805622279 215548940370510614 107460466181216814 27233771574337798)) (.seq (.w4 38493049537895102 298856664260483734 118715604142727574 308716483348466894) (.w4 227508702110487578 341080595333716294 53130027573126710 11611162774935894))) (.seq (.seq (.w4 214982082098961694 83676104586273954 308748115787190442 53271048774034021) (.w4 226665728880346598 309872100228666434 105905568038326921 53130027559360822)) (.seq (.w4 214982082098960726 43276779857813511 83676104555995438 227088740135145790) (.seq (.w4 228207458767931178 214982082098961694 19918887100582946 262271239617581110) (.w4 344637485342595370 113367566614466685 231030008466971622 342347219865377186))))) (.seq (.seq (.seq (.w4 341084233127496738 53271108905539670 11332565628290534 226665728678625578) (.w4 181104032892261442 495860449353985 19916044894935958 143626006461091758)) (.seq (.w4 227085463067889518 60879467260356062 88314395342735146 104786024419755506) (.w4 262264663894720834 181100523873704234 310398753505221165 180923291966048530))) (.seq (.seq (.w4 53271048521193782 226665728880346598 140844718856541250 43847142984451225) (.w4 227931309701142482 235778061246858406 310405320510085378 94226241766106390)) (.seq (.w4 219205568168661798 53271048521193562 226665728880346598 134793006857262146) (.seq (.w4 310404461275189877 308744542468376242 136450069526677153 68330543881855526) (.w4 283381983241904846 220193221776185902 55381930445314158 227083169443155702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62559568133822550 58196572834694954 88314378162341546 262271273889367538) (.w4 54964549935241514 81707679249506887 161921759628167798 34560174031180094)) (.seq (.w4 53130027564996918 182473070941772118 150069527849015262 235772340520816546) (.w4 313494634627930302 94226241766106390 308712274298343546 72230843911106))) (.seq (.seq (.w4 219346065224834498 53130027557521366 182473070941772118 61046562857228254) (.w4 85788289012800045 81700854637994614 87612473187306102 227081614702873902)) (.seq (.w4 219205585422846950 87893192203638874 262271273889105386 61051446306609450) (.w4 248473687125200789 55382424313464406 131945705611134486 138982652868759358)))) (.seq (.seq (.seq (.w4 329964567022864070 341080595333061918 53130027552810550 214982082098960726) (.w4 11611162774932386 90432565022916926 219206362843915518 53130027580201050)) (.seq (.w4 214982082098960726 286085823869815214 178251530190132109 279436733507504250) (.w4 330386577580039446 225820178555928970 39062612910772862 50176219576599746))) (.seq (.seq (.w4 297314543665879986 34552258167112902 227080828911026178 104782352384727002) (.w4 11188984668815682 341082261850626258 290384619216377822 30195615187667590)) (.seq (.w4 174444965383441374 89871325543994314 170086338015204410 54676868658439646) (.seq (.w4 225679445468977362 322225018878598423 49751215659099014 212160683769918) (.w4 41167061857402882 11336306532359706 94795379907985738 260864358595496466)))))) (.seq (.seq (.seq (.seq (.w4 493648544866562 109151686971431574 11621251742239738 50214986156939474) (.w4 176281149505478741 227509088658461314 263395502085740878 106891133918059058)) (.seq (.w4 247635494273096742 287742882649810198 215539865213016454 39618773350812658) (.w4 108300798073577734 288589347411138562 226658148091632318 227368346862819286))) (.seq (.seq (.w4 344180483684636998 86204780439078642 53834105847351082 55528307385763318) (.w4 52707849606337602 73819473474422230 341079564429106746 241160629311709590)) (.seq (.w4 242281164647629574 493648785507410 57500122461837974 107876953468634602) (.seq (.w4 83671205204103811 40183857942174466 269167045710513098 166703557141136506) (.w4 34974453691652838 214845008229629966 11614135093631294 225679445468977362))))) (.seq (.seq (.seq (.w4 65803290822772114 54401999295552206 52708476540357606 286050854289999318) (.w4 74101554195269682 57500122461840862 53279208944241570 182473070910047718)) (.seq (.w4 22558271291987934 24981602119787778 159390005188559638 89871325543989646) (.w4 214137081574261126 227929449979516878 279020065792786750 228066794469263182))) (.seq (.seq (.w4 74945373381264906 62560921031738842 107039168577216450 290274302013409338) (.w4 329960710141445730 226664689335207402 166749242871714882 30196972397337345)) (.seq (.w4 27663796586091170 502547836765122 73111399376150 248477235030989462) (.seq (.w4 261984365884543266 279020800393681042 272264039338412082 228068370549121082) (.w4 279057663989455170 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1676,6369137166115763839341445446320139),(2202,64306536344959343532713296751639109756),(2201,12806758903543578913404014475680483086875628165189620388667422),(2049,23294979555857902446866996893719562889195103330350),(1055,22107888633112191016240654835990602365888241188898),(1000,179608140314863871131351320004044769617084689284669486),(1765,1277626660814614312797124034604),(957,1262929740963805081832094895369053671303394571965035675672),(1904,5731571942757689650658502852875994387152707630),(2344,34231779186567035046883622127094997020),(2032,4908855693223394106517332360831049),(2273,234137532467115383831726817494778631168028),(1982,168709005135962012893327253560619924579824923594405690838513992138926070441480984998519485371058439561579895030251524)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 62559568388628217 53272246820341546 74944720497083878 226664689334683098) (.w4 11614040592684098 74135140893264302 150980747121860785 294503332951822357)) (.seq (.w4 341077623311503554 148830604796536035 279723130438619334 28650268701295302) (.w4 148690966831105682 89871080730204894 497200451224206 147570564667745158))) (.seq (.seq (.w4 225538716606074994 150951094737508614 56654559365372478 291961618542041806) (.w4 107174258165745722 107037815805909330 344180221683639774 53270996974110306)) (.seq (.w4 97322788599432678 76070628992157146 226664689335731706 11332565615973442) (.w4 228909866270654762 119143270107161762 319970164173933726 277754442168344330)))) (.seq (.seq (.seq (.w4 85500783780496946 294500919114009730 89308439908259926 228207458767931814) (.w4 321099140415166762 74101755814945198 119179877128676514 29204285144761717)) (.seq (.w4 94795560223476766 106891043902917138 27796098486698726 242286954527270042) (.w4 34974453461360898 246790493718381318 225538712175582458 19917990500309138))) (.seq (.seq (.w4 74108086869494942 344183936726669634 228207458767932238 11335928545089834) (.w4 74143541552808234 250591063299924073 57497957903829422 226664689335207402)) (.seq (.w4 119171145649820738 34840102543098625 259171570309211290 94653548030664962) (.seq (.w4 112663638692143734 253123968656414666 62564507484627122 228207458767931178) (.w4 303366216882395434 94795379746901306 329860912261696018 260866089437299781)))))) (.seq (.seq (.seq (.seq (.w4 28087194461471578 245665981196739738 225676039596874598 147007129348806918) (.w4 74101923591425182 341080569452239170 53272208170493494 182473070910047718)) (.seq (.w4 10485288724928478 285453073438015818 294500790161836674 53130027580201050) (.w4 214982082098960726 291265013344275771 255933740456155526 330388381544287234))) (.seq (.seq (.w4 227649435105297638 103374754050808142 140533269162953106 57493924777107962) (.w4 330419773462741558 216251476665762933 71573520063970 38354249279808686)) (.seq (.w4 227367968905568518 302522053987473734 144615128923445214 107876472608463566) (.w4 494108102697218 144330552787016342 94795560306320862 75620079435581970)))) (.seq (.seq (.seq (.w4 142077035022321802 247630752629203030 330387986480958238 297315338161688590) (.w4 493648544859534 107875892786829974 76071767203187682 225820178506253818)) (.seq (.w4 140530640900526086 57493924777107962 225538712339947662 330418059685989198) (.w4 330385559669906385 87190509969018538 329961303058621674 11329687798481214))) (.seq (.seq (.w4 57501767436143522 226664689335207402 239439722889286722 52425322447176950) (.w4 227085033600258366 285777555918005726 38072821374454774 108017197292526126)) (.seq (.w4 161505388452184066 227367968917099214 107034152198805830 81981556267754974) (.seq (.w4 262271273889105386 64956911608469802 39909581446776358 330567245622345742) (.w4 42724266845082017 288588819190714874 227088211940147766 74135454330329050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 288451517882115089 153764826614267906 43418874822592570 318850621787014254) (.w4 53271048775997750 262274379313513958 104644883324672298 282392324005864627)) (.seq (.w4 52152192463478562 166995116712723922 219346065331001654 53130027594098230) (.w4 88314412523129394 262274379150722546 52990265068298066 182473070910047710))) (.seq (.seq (.w4 30195756071229406 177409519003960094 318006879887368494 341080569563255278) (.w4 53130027559364150 226665728764483926 64953544384386114 38501548500159418)) (.seq (.w4 140852162141421570 280142920598227657 155305508537574738 227505420755472290) (.w4 53130027559364150 182473070941772118 317998337163728862 328834711602373455)))) (.seq (.seq (.seq (.w4 330532061273858894 52435239502914383 104648409619039686 330560343633503710) (.w4 177409235613327253 107735670743180350 223984874607810990 73665167434882)) (.seq (.w4 161500848748697602 227649826134497590 341080569452239178 91832832551622746) (.w4 262271273889629690 39905638681221418 318041609158721550 168120561381875605))) (.seq (.seq (.w4 38492865157860342 245938763206560774 271135463846651026 227367968917097502) (.w4 107882240736041286 53130027816913890 182473070941772118 44553918562506718)) (.seq (.w4 255901069911195662 156856777744386786 106750258969248958 235806166498872322) (.seq (.w4 19923161650235898 153760647488143418 213997843088480202 71423436988674) (.w4 44553119699641474 492652091999442 227367960327168870 107034152198936902)))))) (.seq (.seq (.seq (.seq (.w4 53272294089631198 54679681976960486 214982082098961694 344183597479306418) (.w4 101404648193039467 214557580296265646 107882236440942550 229053241158051403)) (.seq (.w4 38502228116052526 282398890748085246 52152192445387798 255934461959669202) (.w4 219209047178154634 53272247071873114 53692994718074342 107180206888789154))) (.seq (.seq (.w4 228207450177735030 255972867678738730 341084233255031577 260582431791752758) (.w4 61438620312603530 80574056854652630 89723436783182602 235815422087996478)) (.seq (.w4 172617825891062342 216243153104077378 155312938986185874 227649826134497590) (.seq (.w4 344180217284991306 53271864557504470 52567060420167142 182473070941772118) (.w4 493798930847710 297282676091593574 38494982272779222 36811518336899630))))) (.seq (.seq (.seq (.w4 329399057306552562 107882236440942902 228207458767931350 214982082098961694) (.w4 272125650115333050 60453470969988818 177965013137819538 105625153809617530)) (.seq (.w4 887639900882966 252978347687086998 209494136090859622 211886742103725910) (.w4 212451629088577426 212587113850539030 227368346873826114 101826298078103138))) (.seq (.seq (.w4 34691797365361542 77762883836813570 49333778983355650 259875030056502786) (.w4 208649814242428630 205975617265538838 203442269458601682 200486692006073986)) (.seq (.w4 197812593825355310 226382256714880490 194716274589111758 192745885325530506) (.seq (.w4 190634762868823386 187679185416951062 219204769353110726 214842469873162198) (.w4 262270758628689650 185990275424524586 184864341156893854 175346814))))))))
def a5 : List (Nat × Nat) := [(1072,39881038839939815515420989597137051678),(807,39881038839939815072690124628853071888),(1715,7707632599821125195921566818902061),(2343,27520358950534535997032980573496410903331442097429648098967598),(846,2698671956886769473229916385752392722649825308),(2063,154147450966377972312170655),(2344,4158295105451319610590324876124188),(1186,4178607233473931957635959342088224),(1000,22107498311539990798851888280694386624847354789918),(2348,2297255813909621559647049469254961216386244636),(1194,18819119641159412730813509607912291153881158131744),(2450,3126554332828015050161164751760202724962426635598342389788),(1818,2297255815571217401607005265395991883490533404),(2259,2297255813909601249997323643410765620821106716),(2308,10345920436478822087228437047399050415656504582546996077273116),(690,5687729910799759821161735885747228273112607315096709826888826413208051744),(1869,1442526653952008304957536452398043929338943393160548093230177310801948),(1337,337073525507414659134408955871678870237976567563698839502060807795345781964367658477020304475698473096094384318589035774643474880190485258715339971579181097496098606425860758295657849588594379040676152180747)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183456923326289009 183034693676762642 182471735173256266 109150969780049886) (.w4 227227420383578614 227084969227786002 5277837446583694 183774927036940986)) (.seq (.w4 289148251536558953 135043227319601474 164879566158895810 107740304984711690) (.w4 326447349702007210 235812497477665850 6404730439933110 43705615323433982))) (.seq (.seq (.w4 70989467818014 239469133780424706 227089169667924270 227649830441129946) (.w4 107034152198936906 70590353957004766 103374105469322850 58196572834696014)) (.seq (.w4 91832815371224966 58900277456865394 85219820079488286 226664689334945250) (.w4 39899483824395330 318840794903543862 214979681200966586 324894714604358686)))) (.seq (.seq (.seq (.w4 54686601195103054 65937825191797922 106468650969663810 265924341121352618) (.w4 261709311876600170 234961857532727522 162208573221182010 97183533025267766)) (.seq (.w4 227368342670346262 219342642136684870 53130027565000246 53834410795010610) (.w4 282116299130734070 52848544011979750 214982082098960726 43427357313534906))) (.seq (.seq (.w4 329968771697935602 268009450312901454 344183614809900470 235780565410063522) (.w4 94226241974377926 293372545242695702 109424984235509194 227087941371241650)) (.seq (.w4 100559089676527070 226664689335207402 255967975741264962 108156822105293253) (.seq (.w4 213997843086905626 214560861834519806 236765727605981250 283802585007065322) (.w4 272266736634373222 79307329282051066 225679316622058446 162490662496836858)))))) (.seq (.seq (.seq (.seq (.w4 174486244203374046 34560839520559441 38492882033770502 227222137420317754) (.w4 302518523524356422 39905677377869790 214842714791018510 178246561151223123)) (.seq (.w4 38774340134570998 249466271260672010 47928538724238530 216244403003396290) (.w4 170086213244363158 330528814164155642 227367968917097502 107882236440942914))) (.seq (.seq (.w4 53272247071876574 182473070910047718 87188542727591902 43418754292849770) (.w4 330567245622345742 105913908762973129 244814843391976954 225534932556514914)) (.seq (.w4 219769633776834830 298436311617051518 327848926389277642 107881841291889698) (.w4 228771439548631850 302516285911141358 89867829329728010 341087145105101662)))) (.seq (.seq (.seq (.w4 46092457327502235 45253577196110542 231871482630838722 209353432953853822) (.w4 206538592989550382 204286720159061726 201049659139888786 198234823470683710)) (.seq (.w4 207805475188184742 232851400881018490 108163466561915350 80863434719038294) (.w4 107037815805905894 219345674371274318 53130027592914906 52567060451887578))) (.seq (.seq (.w4 228774940032178518 227368398395218234 89867769209886566 302516272763049018) (.w4 210057644385178122 261004494937066118 219205555258334234 27796571203213159)) (.seq (.w4 94788006421140426 150941194930428674 196686650967003998 194857020667795742) (.seq (.w4 192886627108984210 190916242140763486 188101419357115678 186271758991561938) (.w4 185145824723801254 253961246733177990 302520945875158290 162486990141589038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 38639263352165090 297311223656029210 328833143721887014 227367968917103794) (.w4 182753214404957274 107882227809327386 296474022767175134 226664689335207402)) (.seq (.w4 199497058538689602 322506901914192302 493906244469870 38044394339771238) (.w4 34835816165737550 85500912818265414 253123968599264238 107882236440944818))) (.seq (.seq (.w4 53271791689078870 182473070910047718 307866392319727582 168394936997840874) (.w4 243266739643817154 42293344028004926 216246382839794694 154320354864208718)) (.seq (.w4 221316579038928122 109150196616599762 227649826134494182 341080569452239182) (.w4 103373890716247606 97322681224070634 226664689334683098 54679681964643394)))) (.seq (.seq (.seq (.w4 493940603554222 31037135866012518 105905567960210134 227367968928634882) (.w4 46411521868760174 16539955663538957 2041301536541178 212731252880511530)) (.seq (.w4 227649435292604354 225392756292524366 65937812177656078 183740215055157570) (.w4 36666219782276390 56651853575292734 105905567744203478 55661876362418838))) (.seq (.seq (.w4 225538716607512586 242568785715206354 34552619183705070 330531962475315202) (.w4 492652091999474 219205589730009958 53272208150177334 53692994703394278)) (.seq (.w4 228207450177734282 329965602181552426 87193855556389766 316030790307257450) (.seq (.w4 86908030001161238 226664689335207402 156045351146427458 326301857524425341) (.w4 290419806842461378 261003232159540086 156014328607480078 52426310041280658)))))) (.seq (.seq (.seq (.seq (.w4 107878555543864774 62559568388629982 53130027594090178 228207441587538394) (.w4 54683074958530858 93952440883841454 333237881970957218 75508924629451681)) (.seq (.w4 258469772577540190 107035466373988942 225533463669573746 228776142696159506) (.w4 228207450177734282 105348570766448938 106751388589131875 263820563179047818))) (.seq (.seq (.w4 163326802310929642 216251150371065562 228068435174951794 107037807215581146) (.w4 53130027595539934 44544632988043346 225820178753191950 52708897466424514)) (.seq (.w4 297280708789077462 38491945730900950 249607781949833242 1343949165500714) (.w4 263857336543019106 285632339774608237 38079452877098754 227790572018664518)))) (.seq (.seq (.seq (.w4 7818250464758778 34560126542742546 216954889378922498 245945360320501786) (.w4 227367968905830806 39906033860286786 261004426287972366 25129593949820959)) (.seq (.w4 30054624242502658 133775846771983134 306884722841948230 227087885571394182) (.w4 107037815805778238 322503062042380246 493940606831546 225680059686265702))) (.seq (.seq (.w4 225392709000825642 83394660852473067 176275716427418590 38773188785411174) (.w4 51307887849833490 136867209774433238 260444757544997070 56794931940362338)) (.seq (.w4 250585320722728766 225821265311761966 333202882281412878 21041472173834294) (.seq (.w4 330522006533242946 87191635304326094 103795566495209830 227367968905432038) (.w4 344183936838342982 53130027592910434 238388746 0))))))))
def a6 : List (Nat × Nat) := [(1305,693292363874475708828239519769),(340,2430955472315731459489656013862050682636599327),(1087,181104809335341687771272608843656318321860803920494624),(2367,40213366126260404798494147119789736009),(1818,222165112691905975494244423038023759368188213916247927441741545476)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76070216675433577 52989461859599866 182473070910047710 302487858626762718) (.w4 169382495820784674 156049633240094686 42714310928571581 233563587882454022)) (.seq (.w4 153759165643038730 328833143968045050 228072029954839210 341084258940688702) (.w4 182473070941775414 43417642159511518 329968771697935602 177400461235356219))) (.seq (.seq (.w4 223993559163144082 108019254311462018 319130211370074114 318005587249403906) (.w4 227084866096532770 227509088646142290 344180221797144902 53130027551361030)) (.seq (.w4 228207475948325426 214982082098961694 318840794938540150 116997742766400674) (.w4 108017197284664382 216243153104077382 227089058047403154 262274813104429018)))) (.seq (.seq (.seq (.w4 39905638681221418 3563400444706830 212728173562102342 330564123096586550) (.w4 20487340045176025 330531111988559874 4152368037700430 227089667710189634)) (.seq (.w4 226665728975119926 235771090674062402 54960864759456462 35959603106096714) (.w4 319122257091822130 118295380406116654 52152192445387546 20058431476139474))) (.seq (.seq (.w4 107178527556575058 70590353957004766 91832832551619406 52990265018484218) (.w4 182473070910047710 318039350016284638 38782921184052281 34833582782742530)) (.seq (.w4 19782192293028706 294500919025667054 107882236440942890 492708231321686) (.seq (.w4 154082774336086886 170086213520269717 227508710594777370 318840794905257438) (.w4 340233503020060955 80404187784102 212727993133499350 228072017198914586)))))) (.seq (.seq (.seq (.seq (.w4 4151826977593670 154046911253775602 281027649662690126 330557783531529125) (.w4 3589753008104761 113930301840761698 43981803219652898 154045756214942358)) (.seq (.w4 492707951215858 227368372644029286 344183936838474054 281027284590470306) (.w4 106752685600088761 89868421928255602 182192248858935342 294500072983827170))) (.seq (.seq (.w4 107037802920616342 228207458767932202 248091568330840362 106890133168521969) (.w4 106750448070101910 297316618092612410 90291630819707666 94649240206117366)) (.seq (.w4 155592987962448802 248056366808502794 52426305970965662 341085878033253830) (.w4 100567438976686166 53272246838036970 182473070910047718 228776598026917854)))) (.seq (.seq (.seq (.w4 28087532673147726 150944218605067147 178246488136161574 53271559874222986) (.w4 182473070910047718 227508710770679026 227652617663610998 294501159610554706)) (.seq (.w4 82973465158854198 38079452877099978 341080595333716294 48344446312424887) (.w4 38491705493095410 94791304762041782 245664198947316894 225397974824199662))) (.seq (.seq (.w4 216251107493091474 214701998762303666 227649830441129946 100567438872087546) (.w4 228207458767932238 280988956233898282 318840794938540150 318004165442741410)) (.seq (.w4 104640879382472158 71425192457733970 20198829830111310 68335062278802370) (.seq (.w4 85498133701009226 248904416723012226 162486178627397062 227083405858379678) (.w4 107037807215712594 344180221683639774 53271980541544454 182473070910047718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318003336646563806 2330743511255994 318840794905247842 82973465026077858) (.w4 38079452877104282 261000964459534662 239858778626270774 297309028664017118)) (.seq (.w4 226518162181522390 108304118288682106 245660930433031722 225397974824190534) (.w4 239471435862055058 227367968987357362 107882240735910210 100567439090060258))) (.seq (.seq (.w4 228207458767932238 39905638681221418 245702200545182962 281834394697927861) (.w4 214279369508594842 34832539130595710 3557116710691074 329860435654804038)) (.seq (.w4 253123968563350701 112663836436012766 245663778084168862 492652080073042) (.w4 344180221683639142 228207458767931990 329965602181552426 280985619170532458)))) (.seq (.seq (.seq (.w4 248902891929771115 52153665743035418 280990206001350098 219346065331004238) (.w4 228207458767932202 318038100043438378 108020366987172061 329405207697892414)) (.seq (.w4 38501738554140222 298857656397922874 262268550964121518 344180221797144886) (.w4 91832832551618566 226664689335731706 318006424689906754 139264149490795067))) (.seq (.seq (.w4 239465444305833847 71422216347826 271134050830328066 141093590664682522) (.w4 226667455245124850 20059342268078166 142606567172154190 78145060406106)) (.seq (.w4 271695012213886990 54825045203034254 332496604816148910 261000904136917570) (.seq (.w4 239471435863890190 227367968905568434 52716692831276026 53272246817064406) (.w4 182473070910047718 44544632819095518 139261344899858446 329969450598466106)))))) (.seq (.seq (.seq (.seq (.w4 288873760414797723 248896857611507894 138138103597702170 2322295390279582) (.w4 318845085574171578 317996967101400530 219346065331004578 53271791571510838)) (.seq (.w4 182473070910047718 25407271262590942 72974180891431534 249740608028609474) (.w4 150098380391515686 107040865054823346 302520481877395462 169384510250488302))) (.seq (.seq (.w4 58796373875562806 103935642599101309 282258943633197378 231303855534056402) (.w4 108023218739026358 287043223669117974 227649439685215290 219342642024880458)) (.seq (.w4 91832832551619406 282111484471477754 52848544011979750 302525734722541910) (.seq (.w4 33425426219211074 70487001072710 226665728818225454 29062624405558338) (.w4 329969450513797838 267759679660921171 175575430554788330 83389493734084778))))) (.seq (.seq (.seq (.w4 34832977276373982 297317060313156414 29068847713028826 227084866218033202) (.w4 322044352163551198 250731031936043734 293372815920137862 156010845227386314)) (.seq (.w4 101830266735760078 53834891811554794 107180206951826934 228207450177735030) (.w4 16677768500286234 341082231782440962 182473070941772086 30057299060430814))) (.seq (.seq (.w4 177400456928369542 161499534307040330 287039628779524890 227090346350412086) (.w4 36953600279744851 105908123233101106 118298764874547306 235806797964054866)) (.seq (.w4 107735610441007114 38078250462814506 227649821851853698 72270854297033034) (.seq (.w4 10914119686489578 302525734722544802 71543421344066 227090346464977198) (.w4 214982082098961694 27101287695880910 83386972727743358 145329118))))))))
def a7 : List (Nat × Nat) := [(1094,18910463493492594163240854897908551218778679549984),(2348,34397932710803787126863889631319433265),(1762,174245675893537058937290659694163421036570),(2343,673482906870045955362845237260),(989,39881038839939815441634013302298845212),(2344,507604382989663038402139267100),(1203,34231779211330672716537889495477461057),(264,34231779186567035563469038827252293697),(1108,391378357796634669323277772148552959483447457828126749)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15134586514641233 254386104820499422 89582394469851434 302518338722270190) (.w4 94230691468743150 322050322167698354 250731031936043734 180926659454770238)) (.seq (.w4 52285568482612242 169378703356396998 219209047178154778 53130027819800666) (.w4 10908793927698994 107180206888789154 228207450177735030 169419312340212010))) (.seq (.seq (.w4 325175090211524713 325219654715119926 282254640054080157 134343856315245522) (.w4 279300613225253878 115339381995144250 108016217769579222 105905567744328258)) (.seq (.w4 298863364610785282 227649826134497590 52712883196074314 53272246818637270) (.w4 53692994718074342 85219820079488286 226664689334945250 493799032689730)))) (.seq (.seq (.seq (.w4 168121433338487654 329959374466778578 158829877164413611 157844014559201106) (.w4 113366273832977598 345018955608296454 19923161459792838 166990160473166098)) (.seq (.w4 344176794307336502 228207458767931398 322506515298720042 44544740075176054) (.w4 169379167407898638 287989182906827062 219346065088514790 25267637430094454))) (.seq (.seq (.w4 30050548318538582 327993984689965786 170504345619862266 164594165609077890) (.w4 107037789931770662 53130027594090454 107180206855626014 182467766462253430)) (.seq (.w4 287037331174004702 37932036649716726 10914102669280326 251432115448417274) (.seq (.w4 164629882535091274 83247231554622313 173325391679261662 149116400705799718) (.w4 234964537644880830 227081228404458518 72270854296246606 216246374272410574)))))) (.seq (.seq (.seq (.seq (.w4 105911516466709614 318840795124400706 107882236440937530 52425047308181470) (.w4 181732305927870894 72270854433875342 216531246745555695 267723104747723078)) (.seq (.w4 174836413774627670 83387840202080946 256784161222626270 177826848256887414) (.w4 164602339002880810 70583116944311830 302518454893087566 20339799242119134))) (.seq (.seq (.w4 107741606382082710 352670602560570 38499105718207454 216248367307757898) (.w4 44549971543786606 52425047569268750 85786296206529095 94225863789709130)) (.seq (.w4 118719710134084522 107597342611540410 287041175084669358 38498899491488822) (.w4 105905584924068862 298863364610785282 227367968905435446 341080595333716294)))) (.seq (.seq (.seq (.w4 72279203817265238 53271821629851190 52708257466484198 53692994718074326) (.w4 85219820079488286 226664689334945250 493799032689730 10912324389512038)) (.seq (.w4 63374109845038242 104361303695624498 281414071934984850 214979681052198934) (.w4 64535072835442998 109148414160997274 31035921199440495 20487030730982626))) (.seq (.seq (.w4 93944358972624022 250731031937751462 34551330693516270 38492882033770502) (.w4 227370172057191234 341080569564043590 228207458767935574 214982082098961694)) (.seq (.w4 44544740064043982 169379167407898638 215966772167246134 227090441019134270) (.seq (.w4 38070613870027375 133349949246611222 24277983393157510 30189198698810322) (.w4 256780394520970010 113365350443850826 257060254585523206 41448528465566230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155313282511342198 231167868207437770 43418874670287802 318850621787014318) (.w4 227088546881013202 227367968905432038 107882240736041286 70590354070375394)) (.seq (.w4 53834410775217642 52848544011978230 214982082098960726 301781529780093238) (.w4 321375229531717634 1759551561736158 167027157320540566 104077359066976045))) (.seq (.seq (.w4 104357098930112274 306005539826243922 307446126533347130 231161352742706802) (.w4 36810470469994802 38492864889162742 327847981437223094 227790572224192858)) (.seq (.w4 53271108638542842 182473070910047718 16958972574763930 216243599763245958) (.w4 227371142686901358 344181492841650138 1760105525350682 341082472296551138)))) (.seq (.seq (.seq (.w4 227508710770680994 176140893204814251 102107592647185458 38072778640007094) (.w4 324189867431232590 94795561212903622 166990589984055442 261002862649999410)) (.seq (.w4 302524218648893710 107882236440942914 53272247071876574 182473070910047718) (.w4 322505123656701918 38041362092851510 34835816165737550 85505680231963974))) (.seq (.seq (.w4 155592988042529774 227647588471738890 219209047067138378 53271791805339738) (.w4 182473070910047718 228778856882575326 212623573226190 29345009751098742)) (.seq (.w4 10910486361998330 65098993538341291 263678932457555534 86907604578671546) (.seq (.w4 97322681224070634 225538703528494554 286227527917962798 104077359066975981) (.w4 104357098930112274 230038042595754010 82827067862228934 148129507378272270)))))) (.seq (.seq (.seq (.seq (.w4 36810023809653686 226661060077757546 214561261092018486 100567344382810446) (.w4 53271108665281402 302515336447722982 225679441179776990 260999370833595330)) (.seq (.w4 170365390405308990 216244510374304170 19920911081604206 107744277584878230) (.w4 107876442418250810 297308998565167286 227643220486855406 290419055216333547))) (.seq (.seq (.w4 107739746667006598 107882236440937530 101825177044454370 225535014152111594) (.w4 55662301660911886 19914975378087162 10916885596412566 36666635248961966)) (.seq (.w4 7530497427047402 300413242294345870 38491705244845038 19924441492165182) (.w4 221316583334026490 302524218661869570 227509088657676250 53130027594098230)))) (.seq (.seq (.seq (.w4 214982082098960726 493940603556558 154047250565899110 108307317771899455) (.w4 227368342386319370 153062105548492915 71552274993266 297309007187214346)) (.seq (.w4 341084220309703662 43422684471302230 10916885596407026 164317608425628834) (.w4 65935932195901555 106468638085154922 29063294250585054 225821265226695222))) (.seq (.seq (.w4 213997885974976778 493017291887166 227931322682909646 53834411046276066) (.w4 182473070910047734 154082434937984990 4714978866963469 299985197079265282)) (.seq (.w4 178246526666087618 290412694376090590 182191918140824246 225680527753024562) (.seq (.w4 294500017148991754 227508701998817686 101826074737183714 52708897415431658) (.w4 182473070910047702 223605637581182942 284222070083363469 170119048326220602))))))))
def a8 : List (Nat × Nat) := [(1194,64306536344954507239139027876234764412),(1214,13577380166630082699337),(1226,777463220856613057013775310859),(1203,510093259611234591109806628929),(1186,2596457948735200015499714023931933),(1642,2596457951153642103679312474939421),(1094,4158319869088989327909187553402945),(1588,7068197149672203184763432706998447328963035001544723372030662380418760733),(1208,944974277911495931028189620525870558335241847442644386380541013065787274173595738)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89582269738980065 253123968544874250 223566458937086486 52426310041280658) (.w4 107879985767974342 344180221683639774 101825430485141994 226664689335207402)) (.seq (.w4 10910344560972866 178213546703135906 327147575354137862 35959602983673822) (.w4 227790572292472834 327179809231670266 301109331691642145 213294159740601326))) (.seq (.seq (.w4 214703798371157062 262440444021640090 103802803279036521 30056548357184390) (.w4 259595736873501102 150941169106359354 261007656079663166 216249904904083726)) (.seq (.w4 214842736250658994 107037807215712574 100559355964499422 228207458767932238) (.w4 169384127968123178 39899204793732026 329959374605975566 35821017284384915)))) (.seq (.seq (.seq (.w4 300553507093545758 85500891214713366 248901835475061742 215966634565901338) (.w4 227649443882145938 344180221683639774 228207458767931990 169384127968123178)) (.seq (.w4 493867695410106 221354954371834726 151370300733594601 100559141139057986) (.w4 5813400613226898 173463079737426050 54824899142813498 149398292208880046))) (.seq (.seq (.w4 36806136950891674 327992017329914934 77539198043206 214561261271975090) (.w4 107882240736041286 261000895581456342 20337192083727926 44548631517534870)) (.seq (.w4 318840794938546178 300445909745860918 246399411253091161 87188546977733721) (.seq (.w4 71253390709822034 147567798683109202 106891039409113906 165015557654520862) (.w4 290414700102097754 20341783584907406 225680527693251142 294500502471776522)))))) (.seq (.seq (.seq (.seq (.w4 227509088646144406 52716692831276026 101825993106458070 226664689335207402) (.w4 169380756449072194 493940603556122 221319769999745894 114216956613140827)) (.seq (.w4 107601392847094342 71552042999774 297309007187214346 214562025728183278) (.w4 341080595333716294 86212215164442710 226664689335207402 329959374509249602))) (.seq (.seq (.w4 221314401378833102 54115296324591962 103796558445348398 31042341129783314) (.w4 72694389530630770 259029175110408766 157283061888785690 48063933406578918)) (.seq (.w4 34558627842953650 38500814838366970 287035200597199730 227646158243433502) (.w4 219349784554703866 60872118441018978 92256131643278826 104499189323205326)))) (.seq (.seq (.seq (.w4 318840795201739114 225397626888454454 92291943274191114 27937312732414889) (.w4 256780411679347062 113928669950707730 281975402776301810 163610205732275422)) (.seq (.w4 227649443882142270 70590259363125582 105625106410440290 493940605658062) (.w4 261004262792438630 281414415562869311 159385830580879562 42721346276104726))) (.seq (.seq (.w4 290414700102094918 225680527680544910 212731304382765322 43418874720887130) (.w4 318840794903545006 227367968905435446 79316078243027270 228207458767932238)) (.seq (.w4 104504145836316970 105628654311113014 278031878803001626 294535296074715462) (.seq (.w4 107735713419691077 27944335080759630 302518106793642974 182191918009354886) (.w4 225397974824194570 52152192596254898 221313039824258514 329959374466781466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107882236440942914 101826641899759070 226664689335207402 49725588586304578) (.w4 41167066322501638 318247815862879038 83253364908950194 14574892161632586)) (.seq (.w4 334045846874686230 136305926118516218 10485284442673326 62561084289122626) (.w4 53271246084048902 52848544011978214 302520799855974742 172199260017596414))) (.seq (.seq (.w4 180641739610727990 227084324854113758 64960788863755426 38922623611738259) (.w4 227649439587173382 26354201822828874 177541189829854042 109292317081802898)) (.seq (.w4 302521877884377398 42720770730694654 325464248762436614 36239918287750386) (.w4 328833143714677958 344180466426515738 228207458767931122 215827503420348714)))) (.seq (.seq (.seq (.w4 227508710690202006 180641739749921826 154082435139315166 19915701374230537) (.w4 104357313620255675 228072017220541206 216111645614086462 180637174253819870)) (.seq (.w4 150242523763385822 221035420901939510 166142832256033618 33847380995154758) (.w4 233557166950129334 107037815805779978 53130027559356422 108443803413977430))) (.seq (.seq (.w4 13018249886761526 177542869180425766 216111645426784722 172195931269306334) (.w4 70461318434990 341082815629829050 316455185702132022 317753352439008290)) (.seq (.w4 231587696825148085 76073682960581330 282111604730562042 52848544011979750) (.seq (.w4 214982082098960726 317475519427184166 65945737679282201 175719174790645786) (.w4 317856611763948498 492591978185106 62561079938057454 76070233855821830)))))) (.seq (.seq (.seq (.seq (.w4 282114890380543482 52848544011979750 214982082098960726 321796269284065846) (.w4 55382729573733390 316452827765084958 317897732059630626 317435631987394537)) (.seq (.w4 633754668434334 39060015542239246 240028948207174738 317864424576846854) (.w4 227790572122998310 53271344907881466 182473070910047718 13019104680935990))) (.seq (.seq (.w4 232574117685560754 10916975790326522 216111645719467022 344178782877325278) (.w4 329962376785891502 50603933116504374 775089167474358 234548750301724686)) (.seq (.w4 316457942847265734 227790572225104930 19924858044484602 10914085594928142) (.seq (.w4 329965636653088818 282223549993785310 47331539516721482 38079169345029446) (.w4 282252123225918294 227790572089975562 53130027594091514 52990265068298066))))) (.seq (.seq (.seq (.w4 91837905121379806 226664689335731706 315642311481431106 177540786117352249) (.w4 280424030432076554 29071991746797402 169383101444456758 180641739854905910)) (.seq (.w4 107034130723312414 344180221683639774 91832832551619406 52990265018484218) (.w4 53411511148152286 217796831866067286 329965636653091850 341188030719137758))) (.seq (.seq (.w4 154082774240788778 178103306577582381 103794501371241314 109292317259665598) (.w4 53130027582432822 248900808888883542 144188294941317210 219205555393996254)) (.seq (.w4 341263294583868426 27796098507283257 178106476372361778 233275099495730486) (.seq (.w4 233838092215459858 144188295005152738 53271791567965154 215122819588752870) (.w4 214983108666791982 134322498 0 0))))))))
def a9 : List (Nat × Nat) := [(1750,133595712001371641210052762),(516,990414600903422572253894877329),(2092,2698716874492382214330414029880249264309346350),(2344,61963425657917851367448641),(1203,38690238431662645432557613),(1572,124528694396148840647598225),(257,1307303371686818667353811976220),(2286,10466040306521883169921590886768672),(1992,694253461222109857763802408852357475721362),(1204,4178683985758138759350699663368257),(1024,808895084406013114817953975223692995755181204466828512317835034599452)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85504718016682913 108444924400442394 341087372900504366 107737208326885379) (.w4 325456603706887478 4152948079919130 492600568643622 7395815597474570)) (.seq (.w4 284222186135423926 1764774405016166 94650361123119902 227790572170973998) (.w4 93108352207227898 228207458767931814 216111645602812994 219346971463325662))) (.seq (.seq (.w4 219205555393988990 144225914787531786 115901636274233449 288129525155174486) (.w4 285490189305186918 53130027580197266 248900808888883542 226665449574570074)) (.seq (.w4 88844734734604374 89722908399181578 137433561245093182 19919523738880642) (.w4 53130027582426082 215123811683604822 253118982203972514 154075674853447978)))) (.seq (.seq (.seq (.w4 115479625620066213 104779405835178266 329962351041914334 88845241574036178) (.w4 89722908399181578 137433561245093182 108298800913785634 4153115566743562)) (.seq (.w4 36239905399440582 227368342525518978 53130027582432822 215827503420348758) (.w4 227508710690202006 219205555393988990 147954587424328714 87195586671616802))) (.seq (.seq (.w4 228207458767931814 167128655987676226 329962350953178678 32831536601831514) (.w4 43981961946924446 33848471938866314 493893358388478 4161365895872534)) (.seq (.w4 20484715525374078 167128655925284050 228072029953003430 227931314008037694) (.seq (.w4 344183936725879802 216111645602813922 169525900585539550 226664419010087946) (.w4 30195674302484482 233979259268301214 89588995825146914 55523698938552074)))))) (.seq (.seq (.seq (.seq (.w4 89301202955998006 228207458767931814 302521877882016834 248901191171250174) (.w4 226665449574570074 287212690194372694 93669472215044241 107741687859979066)) (.seq (.w4 94654776633663410 86908240500826082 182473117991634410 85504718114199518) (.w4 108444924400442394 888374337938594 71414569707046 264099173309941054))) (.seq (.seq (.w4 92685134474972086 173039475766790622 94514807944448898 316448455251921642) (.w4 227786285902793630 93100574024341838 53272246832268994 215122819588752870)) (.seq (.w4 248900886230800374 226665449574570074 316310694192814166 302515284933935414) (.w4 227508710796236798 343618195192717283 493631329992802 232576183513056086)))) (.seq (.seq (.seq (.w4 92679211740496082 94654492958728078 107037789931900222 228207458767931990) (.w4 248900894819292226 226665449574570074 1760105616185430 227508710690202006)) (.seq (.w4 108299041369922983 44966660737931890 70392366957766 234539142459883638) (.w4 1767982733925318 228072029828088634 107882236440942910 216111645602817590))) (.seq (.seq (.w4 10916808498419678 26811283146908834 105482749695819986 20480133113385646) (.w4 115483641235316622 167130283738598018 154037514159464418 253123968536350722)) (.seq (.w4 219346065331000018 53130027585971766 215826507029092694 302518540694919210) (.seq (.w4 227508710796236798 27234067652711123 118996731147527202 88878986089925558) (.w4 255089525979422738 85506208320135362 94654492954921574 172760822732102562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52150375682085902 109424984197498322 219209047178154706 89301005436131418) (.w4 53130027580197462 215122819587316054 108444881442379766 214986583214858646)) (.seq (.w4 105492459675031874 174030754157240870 175720239665840822 83252939748610674) (.w4 177541993193081822 57079310318372426 54819474668193318 118434983900024610))) (.seq (.seq (.w4 11329700682334526 219346318516226978 64530047577425878 52708197335762410) (.w4 182473070910047702 344178782823323614 329965971696456718 26394805293844303)) (.seq (.w4 28077805384303354 216111645604649002 235780578268485598 54960482720359118) (.w4 33426723319882359 24280401490287506 260577111266893018 28087228561429106)))) (.seq (.seq (.seq (.w4 177545704115999778 220187062636710206 280139712398432366 55382184108295754) (.w4 219201904647932902 64530047577425878 52707965407528426 182473070910047702)) (.seq (.w4 105626794485815262 54959997417624590 172194539744989174 169528374486312502) (.w4 306605283698188059 306633480037271794 313352836112646877 328836017098915842))) (.seq (.seq (.w4 54964635867354146 220225914999082998 175713299041159273 260580770664612530) (.w4 226940207243529170 774058380297142 20337406758425202 220184657686102762)) (.seq (.w4 306602036490470230 72840199496213282 53271559622298594 53834410795009510) (.seq (.w4 108444881442375158 105630428026577302 341082815940203294 52990265068298066) (.w4 182473070910047710 143765021600978910 143803702322469174 108298800859126349)))))) (.seq (.seq (.seq (.seq (.w4 37936597910488434 39337500268889094 70392366957766 3870416225116918) (.w4 143766958589025014 227790572224452946 215127754394114382 214983108666791926)) (.seq (.w4 227090346482800962 280388649620022434 30054589991952218 108444928688456538) (.w4 83248008991514459 25126226712661794 174030019726344882 166143910219941054))) (.seq (.seq (.w4 33003561860926418 33432736287753274 42152202801316950 26810506564665346) (.w4 282390571421729546 254810640794583250 214842323703105558 227931314008037694)) (.seq (.w4 101825726850862074 74382565111432682 88314412523128946 217657112123606514) (.w4 216111645502806062 344178782763817282 107180206962185230 228207450177735030)))) (.seq (.seq (.seq (.w4 94230309186378026 65799163409798178 172232674970245430 42011512554724489) (.w4 4011153709793302 172195931236801270 143772997462854262 228072029977773902)) (.seq (.w4 341084250338826194 329965636653094902 169521528308832222 49611234101725007) (.w4 30197852781216934 178108847145425402 248621257975734090 341083859496538926))) (.seq (.seq (.w4 53130027585971766 215827499125381462 219206362691734458 329962350953171566) (.w4 172795624827459674 54826045893316529 22840093920135598 281123813764564362)) (.seq (.w4 116744918521021106 63968446289743082 63693199183775454 55805173705547842) (.seq (.w4 112241537891240438 11194065713302626 104779405835567402 178145122550224930) (.w4 288166791570853809 288198058749926394 330945546072949949 171102973743796990))))))))
def a10 : List (Nat × Nat) := [(976,323983211241419457367807442625903179579420),(1204,61963794664874511782453313),(2351,253190852509369264315230067668197210193952),(2205,2623940684076480207219211678965893592329626636659916423306),(2178,40378755437866906233315820107773476724621802881162),(467,510093259611234598806388023361),(1227,512569139689805350560093249601),(1265,344250686573538194309390476771642936129205200218341409),(2047,5464308732245651932903267164077918096174989340),(1215,66649327866224599867881808889580805394177739458856144435649109271703218488765145237684252)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 495594168849149 4158763145691158 242852704495796350 115901635974333978) (.w4 227649826146818358 215827503568066894 172762209972068758 62559782903944134)) (.seq (.w4 219346971519813218 65798085282569242 93100479521821394 226664689335207402) (.w4 214564804540437570 37930250147237811 33848553549797966 318700177672568854))) (.seq (.seq (.w4 228075199604529910 302518523524356422 171108544482842622 775600268581433) (.w4 117171370026017526 227649847568565082 216111645602158926 23965779210868702)) (.seq (.w4 316871178777986486 66641226097164978 264242066936761262 257622109397126378) (.w4 54958910525218030 111538035186404550 219201870095385154 108444881442248794)))) (.seq (.seq (.seq (.w4 93949259454548922 111576784340454018 36243543236748129 316451388734378750) (.w4 278035509009521146 214563095074904986 70590259363122170 96056177019652102)) (.seq (.w4 96617889975306958 85504589083379194 248897115212944174 108444924425082970) (.w4 64538208119621454 53270893894896018 182473070910047718 173004713608550366))) (.seq (.seq (.w4 252000392334221130 93104396305892886 228207458767931794 219346971451659330) (.w4 219205555393988990 41455034307415050 211129893979390 20484715525505150)) (.seq (.w4 227649443882146130 115905806479562927 103381338438703278 248897115207963590) (.seq (.w4 219346065074625562 86203620784154166 228207458767931178 108444821280069930) (.w4 214986583214858646 169558662482565442 169519904760206349 330004634885891234)))))) (.seq (.seq (.seq (.seq (.w4 52708150126257401 55384185553880810 121671306154285774 10485284558015546) (.w4 297311141764333878 34974453461361510 107875892785250318 252137869938726966)) (.seq (.w4 221457187672365210 227090346435872210 85364461643797203 234681735419856906) (.w4 214982081987676490 39485191506790779 38492890623705102 227367968984341750))) (.seq (.seq (.w4 299316745664403782 52708150126257401 299282252827920106 122795148739153538) (.w4 218357505373307178 219205400774252602 130254145554421902 169522129460209118)) (.seq (.w4 329965971699338762 55382183874693655 218220225439403426 79421293129829898) (.w4 82974174981458594 308890365093152658 128705350083618257 299282257174929994)))) (.seq (.seq (.seq (.w4 72838210998309958 39905677266587146 130254145645117454 214842714705569246) (.w4 327426610922689327 260579387556167906 53834247587830858 62700469042087410)) (.seq (.w4 78827770020822 231448071978946174 170929470143535542 239471435672783870) (.w4 318840794938541298 227367968773442070 214983456447469658 221175652568341502))) (.seq (.seq (.w4 341081278070200470 169522129505682970 329965971699338762 242850415519500823) (.w4 214842735979463238 320220850620537158 320290101614151986 128705285658846681)) (.seq (.w4 110129307385406350 214983456447470762 493799033867262 130254145358340966) (.seq (.w4 214842714705569246 239890336758144307 297317167653126358 72578537031154) (.w4 322643245448501786 122795148904566402 221457097477265722 182614770361108502))))))) (.seq (.seq (.seq (.seq (.seq (.w4 170929538835880258 216246447472706802 10916885596406894 227090346435872210) (.w4 38463969587697982 272820783243396534 214842327981294450 39902370253314374)) (.seq (.w4 263004781536280590 322931678325573841 311700433321789750 128705285679948829) (.w4 6974530941690522 170932734212905754 39900437507279870 90846381890273294))) (.seq (.seq (.w4 125334612600490006 126456608328323794 341084241748891958 218501614633949274) (.w4 252137771162997830 221457187672365210 86349571393430690 277051282852219494)) (.seq (.w4 326302609138058998 291963581170918918 104779380066034566 19921662489600870) (.w4 126597071006008850 219349784554707242 252137874233435702 221457187672365210)))) (.seq (.seq (.seq (.w4 125365085448774818 106894054759408929 64116175983939022 57493233288420374) (.w4 227507722849687614 121809994927773662 39029676737236390 298716541195321362)) (.seq (.w4 53278676417976322 227367968916710690 10488140803279866 93667920941515070) (.w4 53552240044745394 326301780218027714 293377501588556282 122937874768799258))) (.seq (.seq (.w4 341084220190821766 252137874233432154 221457187672365210 125331906749736098) (.w4 40437051604009258 42292966055411718 225961388429083042 122061483631646682)) (.seq (.w4 62419492280278114 68616979548931554 218360868334405938 86314719926884410) (.seq (.w4 295907692528732834 26080651163670582 121386931976078170 233557162835517658) (.w4 216244364186551534 215264884110068098 297449852117784558 227649826134497238)))))) (.seq (.seq (.seq (.seq (.w4 182613585059846474 169525290688518466 242281113289425670 493768800280834) (.w4 221598869867928214 329965799786092630 62567770592349178 53272869634117274)) (.seq (.w4 216246447536415162 43278124141577314 242286954539194646 34974453461360898) (.w4 226658332957147150 341080595333322714 218360868555659354 221175652568341502))) (.seq (.seq (.w4 103799071257467030 342660941232802722 53278169598468785 89870844254822082) (.w4 343192207481441782 342629111334374734 104779380066034978 218360868439398698)) (.seq (.w4 221175652568341502 125331906975832214 107596277363549475 216956671850778254) (.seq (.w4 49759775450798086 212160948150562 38070665309650946 335873767648199538) (.w4 227649439692688974 218360868335589706 2325336302491706 125467919806300642))))) (.seq (.seq (.seq (.w4 493799033873886 182613447620371302 40155203154942274 82968024562994202) (.w4 326443892157652498 34832539141473338 109149535087304962 107034152198805830)) (.seq (.w4 86908695484638686 493799033864610 219205400774255462 214842714700322958) (.w4 94793259181741126 128846087842339763 297311201958625502 73111112976082))) (.seq (.seq (.w4 122941809214164622 293370187450483906 121808745046549446 344183936837684718) (.w4 227507722849818678 62559138688079838 108025559337207594 318840794938546178)) (.seq (.w4 219205400774255906 227371482195105934 226662898488645594 28923836748309447) (.seq (.w4 30470415731461082 65937542728715742 326866632860960746 322506622706060258) (.w4 15130197251236939 106751852383505890 89861940786569474 61964290))))))))
def a11 : List (Nat × Nat) := [(1579,321247824536597065504305456020741945434123),(2344,7563894733631409168449),(606,23295068805119424944125802898392742632514000371742),(2126,316951038064029605764297990178),(2366,5172524533425890537571500719194142),(2194,42373889014048629629930581970335801491),(1834,282284484690467964760046575627),(2275,2832513182396003656668066447059636499011231822),(1868,2576148304148452611806060960022559),(2214,2843689418781871961168970425118763533538181274),(1204,62267243604869441720492097),(890,279060455073053450189302453002471530307612),(1735,21468258662057340050835149385959496864211377831964),(2102,4787193422648555027314883821723793),(2376,279060122563188312824030501111261175226396),(2289,279060122563188312824030568678450262450204),(2322,3638290914995680792132299611746845140135953423583078034720751262808427384632172215607907844349977),(472,14274199986504702922251244329170818052702111082101107902224681679527837707)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 326872851958271477 262971654273829510 54680248953538126 20340263114706366) (.w4 322225787700710338 62560019088738386 223985338447627874 44550014382318258)) (.seq (.w4 334472371325305966 214842693135959598 218083241753385278 214983456447469630) (.w4 221175652568341502 103800883733665942 38038132128025006 72303662795766))) (.seq (.seq (.w4 249601687533193522 107882236440942902 227507722849687614 318840794904598494) (.w4 47500084821200398 36812746697540574 327851911477788870 104500877408409926)) (.seq (.w4 125467524582932790 214983456447473118 301813113624372515 227509080088585170) (.w4 322263394210480226 105905559373155789 219902353481342646 38072778649832426)))) (.seq (.seq (.seq (.w4 324189867431232590 293377127901757638 29062345084314914 227646716495987106) (.w4 341080569452239178 214983456447473206 322503143660653446 53271108665933862)) (.seq (.w4 91269869874782898 39905677266589918 125327066537328654 221457187672366078) (.w4 329965804075161918 334504519312939370 298435856278162909 38498731779234746))) (.seq (.seq (.w4 320532157352969994 227790572212787158 55668336194685946 340911164144422358) (.w4 320533445833720018 227507722891370058 20340344589719518 39905677390322326)) (.seq (.w4 493940766480702 63376837003912038 218357947741833546 302241076055087162) (.seq (.w4 38491705244852482 219910372276765754 122374439439637594 55671458549795462) (.w4 105905580726226366 334469949187625722 72271352472864218 312514428383070754)))))) (.seq (.seq (.seq (.seq (.w4 39900437507279870 104497918260740110 227227231428349418 107882236440942910) (.w4 182617394687839202 221598870049593666 329965799786092630 169520965552904554)) (.seq (.w4 281837070657818091 99010784001597118 52707815119325778 57211543830201826) (.w4 238059190391866974 214561218140111146 221457097477265498 54819912543312026))) (.seq (.seq (.w4 329962904839980590 261673441556112862 28085265862432890 261745003029007322) (.w4 32583990681077869 128284233071797642 120544873578699954 76211340776251058)) (.seq (.w4 250590474675881482 57493173155203434 53271924714440662 216246447536412894) (.w4 322499969618216046 55663899511825254 107178514545315206 214982082099615706)))) (.seq (.seq (.seq (.w4 344180221797141474 221598870052870202 329965799786092630 169520965552904554) (.w4 238096470644558778 126883304774115741 291970392989180218 219345923490516342)) (.seq (.w4 221175652568341502 307971616809621654 71427310010042534 68335740972638226) (.w4 283946333192522370 99011037194298034 70441902583253586 52989307239859690))) (.seq (.seq (.w4 57352289642153570 91973647367609298 214561218140111146 221597933867047002) (.w4 105628658379990178 86666373508695574 49754548303758709 107600537914121454)) (.seq (.w4 105633279982371914 344183597581930006 126179836596757411 245940004394836898) (.seq (.w4 277190508580376090 227646587614727618 125328406590724430 170932987513342914) (.w4 62559967721751794 53272246843672362 39905677266592434 252133854237884430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221457187672365210 219345932081112226 119525013384925906 6794237868050230) (.w4 296605457157783574 297308904104338282 5419447994089498 234961239158626318)) (.seq (.w4 226666858498303106 227509084351043922 1343962051057990 39905677389006066) (.w4 214842714791018510 49188609140228991 123357651969581642 219347834764987822))) (.seq (.seq (.w4 123254151865633198 122233276820948745 49759775366778222 38632442701218774) (.w4 119698194071880774 218364716737305526 3455011449411642 105630032690479158)) (.seq (.w4 62559173090285534 55663409714366250 103801162822257602 53270893949557714) (.w4 39905677266592434 252133854237884430 221457187672365210 219345932081112226)))) (.seq (.seq (.seq (.w4 54822425083713834 7680119887859178 320814362559054678 108305973611923154) (.w4 227646901286935374 218360868335589710 170932240381973574 214842714531239938)) (.seq (.w4 104648052841055474 219205400774253874 241901017255057550 83387157442661937) (.w4 107735602015436802 227650289826341122 341080569452239178 35537290744401238))) (.seq (.seq (.w4 35404551473922270 127861182844437462 227650393174906906 214983456447469902) (.w4 101825542109074170 221459115996814642 493799033867262 221597731894797158)) (.seq (.w4 107594884865428226 106755906859507098 35396275338944770 30047687864550358) (.seq (.w4 328837082174783918 277189864504760346 276479755896691802 55669323886691846) (.w4 86907007575330166 91270015750834714 170935216791029226 239471435752475646)))))) (.seq (.seq (.seq (.seq (.w4 318840794938541298 107178514649123230 107880853461211098 227507722850733026) (.w4 219205400774252510 228919594567014542 54822425083710342 38774338978549226)) (.seq (.w4 6546228091620342 4574975546821598 290273056266977994 227649847681156650) (.w4 219201904536525130 218220139657238618 291995982296196258 79557860858529))) (.seq (.seq (.w4 237779270312723526 6974298988288398 256779393919421342 231165106460494454) (.w4 239470052773003842 107881836996791822 182617394801216482 87190041774725442)) (.seq (.w4 104501409823263674 57493417960743886 312509218598226322 223986498052888874) (.seq (.w4 493799033867262 252138475335918438 227368170775058518 228919594567145434) (.w4 45355287567995602 220385551911950 38641552350053082 287035200851477406))))) (.seq (.seq (.seq (.w4 227227231417205570 107034152198674750 340902166084133838 254809154735898834) (.w4 182617300018204302 221598870049593666 10913913684564054 90707864662082267)) (.seq (.w4 108617350149642302 120542292307943569 21043478202623454 54403476810696662) (.w4 228916360335394266 108585532998618086 72833383293716290 57498911282105222))) (.seq (.seq (.w4 65517125548837294 86203410374527994 108025559337207594 318840794938546178) (.w4 221598870071083318 227368170775058518 169525221973104602 82826400992044194)) (.seq (.w4 218501614412695442 27936617241805531 25688531225903414 129168592570359710) (.seq (.w4 355131554464825 5843867800504074 28781583024587690 254813058947026462) (.w4 129165130662743638 0 0 0))))))))
def a12 : List (Nat × Nat) := [(2289,11693418200779608461014032008095409980227765534731),(869,8397548987900195399637178262061086),(890,4158319869088952434421040134299713),(1859,39099763078817687651946060575486035317589673517117),(850,48664872711796093815586840),(1691,4158295105149604741095119791857692),(612,4158324820849109575942139730796609),(771,125133231101933052258050190),(147,4158295105149604741103367739744321),(182,133595527281722727777689747),(322,21270224080857965830314512875134361611),(917,25883004445634206116619829796620033948283059051035744067887412751521600464212868564822234313272636711183923473084890702060071032807657565279421712130056)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228073425794177557 107882240736041286 182613550691191778 54820475287574850) (.w4 104640545338368974 216244510374304170 10916885596406894 221175652568341502)) (.seq (.w4 129168386417432726 129130659300713461 108579605933005226 56789232518760258) (.w4 86203410345040850 65516326682953226 70581604978198314 312514428383070754))) (.seq (.seq (.w4 39900437507279870 104497918260740110 87190698755562094 214839046803098502) (.w4 107881845556844862 221598870053653474 329965799786092630 126562012303530346)) (.seq (.w4 182617300096588970 4119925030328642 11339300221420790 182617300111133758) (.w4 330071860776474946 30195390771464442 214704115935156206 297315338148976966)))) (.seq (.seq (.seq (.w4 312473043128224762 64536627463392254 110691385577242630 27796098498626766) (.w4 341084241759898678 34974097135704126 109706575225095250 239464851765920042)) (.seq (.w4 214983456447470762 80863759952481330 55806354775549078 242286954322267206) (.w4 318849853084991786 493648544859534 258193009417591446 182613584948042350))) (.seq (.seq (.w4 109850783149660482 219205400774249962 344183597530028174 340945260822043247) (.w4 55805727973384094 99151529862700274 70581527838662342 227643014342446018)) (.seq (.w4 214983456447469906 108025559337207538 318840794938546178 214842714596770114) (.seq (.w4 109852526864046170 219205400774249962 238067965101807758 300658447382160546) (.w4 227790572212650866 284370082374716410 293370187424796238 261705111252967778)))))) (.seq (.seq (.seq (.seq (.w4 344176880253079182 242845768362826350 182613851347550326 64530047724099906) (.w4 312509218632960770 493799033867262 125330098497856358 219205400774256094)) (.seq (.w4 227371482195105934 226662898488645594 68189840934477071 108587925167738446) (.w4 103653235457723814 121815599766905774 53271559616666894 260722796496102066))) (.seq (.seq (.w4 318840794905248878 228072017027334466 341084250350491610 182613559281129562) (.w4 109850783149660482 219205400774249962 344183597530028174 229475091715955310)) (.seq (.w4 53552222864875946 89862799780814530 214561218300676726 86379310863029314) (.w4 312509480736071869 53552240022456746 64389374520133090 299281647197948434)))) (.seq (.seq (.seq (.w4 54959692237704262 10907475632262190 218079432124205986 109850783152674878) (.w4 258190187645570538 219205400774253838 329964614375381134 327259992932424002)) (.seq (.w4 108306922697596818 110558430580116554 109852565572886214 258190187645570538) (.w4 105911520761812038 64530047767616150 312509218632960770 493799033867262))) (.seq (.seq (.w4 221598870159041382 329965799786092630 169524998630611262 82831812936309034) (.w4 45391188228638610 109852277801426226 53271559778281014 169524998531130034)) (.seq (.w4 109571189271370026 39905677325182038 493940766480702 258186747365892966) (.seq (.w4 219205400774253838 329964614375381134 325282869162219842 109987199707587634) (.w4 110552645133214362 64538126459410858 108021238841542122 44550723152710594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 332502046488331374 109852874842250410 227367968916704746 218501614633949274) (.w4 252137771162997830 221457187672365210 33253057523950754 83387728568716226)) (.seq (.w4 183735280100904490 326301741770149218 53271048522762154 218079432012800690) (.w4 126595069523466302 122935113137587730 27802571108460058 235921173927890510))) (.seq (.seq (.w4 353009829746666 216252266963076114 33426328461839358 7679287708680374) (.w4 128846087590707614 54686987823287718 227367968916704646 344176820077533510)) (.seq (.w4 227507722849818678 219205400774252510 109428570690623630 131098557666623818) (.w4 52434784080037322 312482883190066666 64535437757450966 94790012059060554)))) (.seq (.seq (.seq (.w4 100137680105282191 124344871694698658 33290937922159734 30478803884121602) (.w4 96197966798192770 48767942843631854 214698292014942518 218220139539794914)) (.seq (.w4 108016909345560642 214983456447463842 15974364463531371 30052721565964298) (.w4 52708021238042190 91270681506155342 37656815318533610 336858474779577330))) (.seq (.seq (.w4 216244458977958954 33706909827006598 40604090397557506 70753159545966) (.w4 34833582782873610 122934408981185506 104498472016222862 227086854558000666)) (.seq (.w4 182613585059321818 221598870049593666 228916283146967126 52287973401889830) (.seq (.w4 293370187185720974 344177391253915078 125328333563039214 239187112162076126) (.w4 318988915535052870 775110637068546 1618599231815682 125471467438548002)))))) (.seq (.seq (.seq (.seq (.w4 219346314321533226 252137771162997830 221457187672365210 293367648913396434) (.w4 131107473863411142 329962866166269386 85646566810428894 94793392213140122)) (.seq (.w4 54256295779338870 57493263533803086 65550707898911622 298716407842538557) (.w4 65514926765575166 30056608486720582 122936809685975834 55663899341167246))) (.seq (.seq (.w4 107882236440938926 218501614517685218 252137771162997830 221457187672365210) (.w4 121818799631958346 109427398075157294 52011454964499914 52434784280844586)) (.seq (.w4 55809712476098026 71423440099983 2470845296877834 110275125941046694) (.w4 125470544031321678 52152192412880526 109424984197498322 227227592152387050)))) (.seq (.seq (.seq (.w4 344180221797141498 214983456584700998 295903427858830035 61856035503146474) (.w4 10910876987623930 218360868439395234 61862581050838507 109292317056501558)) (.seq (.w4 233557167003731134 493893363245066 36241571929980930 227649826047992962) (.w4 218360868555659598 131382270249080802 341081295250068174 329964214948662906))) (.seq (.seq (.w4 25128935657281834 6544475760034514 360895376064990 38633623845535750) (.w4 107738230305923898 64107860926859066 228067520153984098 227649830440998874)) (.seq (.w4 218220139437168970 169381576606160962 5421728638504362 52428547970367490) (.seq (.w4 12494388746718854 255652497387227353 94648819283599246 53271933509770942) (.w4 232572635921842530 316448244829061882 218360906991608762 232610646540097602))))))))
def a13 : List (Nat × Nat) := [(612,1551040401873385489276363300703731258493804657656075632656),(147,32156805274643975875855595755546981474791978278923),(2136,21270224080857965830314498031526035470),(613,2821326055478911014442852645827925667815694366),(608,2843689418781324279164430022889824312393744538),(465,6110709111962278726261690555109920169186656288),(1699,42540468506032815396740650961621639306),(1204,7563894716039223124033),(890,344400153256675765477841437025862960029729),(439,507604382952692975866378297372),(1652,17294770187265175168421551947696105368358422329792784679888634220260601667642680754997308515611148299)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 221457187672365521 125337236840973870 130817095459344022 226664655047435742) (.w4 125610095996896058 227512219647283922 21885672867076062 16678412727288278)) (.seq (.w4 29065480458273022 21885672662073394 16819163100545494 44543421507371266) (.w4 42996606435132650 105486645216739330 82967152492611822 227649826033699550))) (.seq (.seq (.w4 218501614413093198 169381576606160886 104507994078905810 182610724400988986) (.w4 233838229763070274 78781676936433274 128986352634764089 255052027797113826)) (.seq (.w4 93248123268172390 79307208972896814 16821117081553106 232575835889402054) (.w4 131382270105682746 226661558273118926 214983456447469658 130817095622135314)))) (.seq (.seq (.seq (.w4 169522284092401118 281795470698813750 312516043553966842 91411835604895522) (.w4 57492881097426410 123084569379276378 10907475555978634 218220139540974498)) (.seq (.w4 87193516409428118 98876685225526806 64256200666981706 53271929010326270) (.w4 57211543559931354 123084569550980702 221457097477265498 72834311158831258))) (.seq (.seq (.w4 93951899778909718 218501644477473354 25125323619666566 57499216378531374) (.w4 86034095248574422 294923097068342054 108165064169956018 226940207243135986)) (.seq (.w4 50314672177218614 633342319985750 27374281176190418 30057553403904578) (.seq (.w4 93946209840857306 316311226874012450 214561218164885214 107034152198805830) (.w4 214983456447469658 52431361076959222 55664337694428806 126736331121036922)))))) (.seq (.seq (.seq (.seq (.w4 54827321585767122 89870125985664498 101544508656950982 254807750329042894) (.w4 254843660540643574 72694810441747813 105625638990322818 256813607408044054)) (.seq (.w4 288866321315334561 91559273407912954 107597608985363946 248473193215754818) (.w4 633320881456054 26250829401228026 27936616952439610 315751695745617490))) (.seq (.seq (.w4 107882236440939946 218501614517685218 217657086515942470 52435217872918574) (.w4 109145145910169222 277186205116075498 130395943810436758 329964214937000246)) (.seq (.w4 255368793359420843 92816375766915990 97602249448293114 312508445472005822) (.w4 85640387429468714 104647979832641350 125335192432086442 72833323236002846)))) (.seq (.seq (.seq (.w4 87188572812676026 107881832713096070 218501614517685218 214983456447469722) (.w4 344177395593844778 130817095513083514 130438876493845202 236941283350354093)) (.seq (.w4 108160064818185630 38070648333206754 36100366248379330 211129855313094) (.w4 4011153713463298 11329992956510318 130817095423036482 182612064629495798))) (.seq (.seq (.w4 227086498344412322 227649830441130322 341080595333847370 54686279131113015) (.w4 166992337950015502 153901389220217398 104930206633628146 324615996139742774)) (.seq (.w4 219208931316404654 227511210257619018 154178251483060190 10495446542651458) (.seq (.w4 333620000852447955 94374676042810214 80292345713987954 268887288805656602) (.w4 219201891628295438 29206196580456538 291120474821169690 227084406426503598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 27092630311962859 213006199378091706 277895244156175326 38493217079368950) (.w4 80464076276186 159244912882811738 155734915157002474 133631136450810578)) (.seq (.w4 139405187504476226 341080595321657654 227512653545409446 104789129712572382) (.w4 11188984668815670 345309334164640467 153197182182694522 223708927203287942))) (.seq (.seq (.w4 11619976047034678 138247879744228262 344182008314406390 163862102315172150) (.w4 337287812730397706 154604896354766926 344180204503768794 169518624709223586)) (.seq (.w4 145038866034106075 103512429419069895 29204285409658090 299278756484947482) (.w4 296888933795436854 10913716121970230 159632753529520426 229903580035351118)))) (.seq (.seq (.seq (.w4 94374010249615754 236090420267649418 297317021664085058 493412317987922) (.w4 19923238965154354 41170433495732302 169526785235420718 226658057865986378)) (.seq (.w4 227790572212656438 219209047067137090 104926448534100058 214983456597942518) (.w4 169563558728112486 39905677466215381 227363004020359182 25407769471719386))) (.seq (.seq (.w4 105907187052381086 327852839190071530 146439339032252958 227511210259585334) (.w4 322500845853153246 55663268085436282 154182894513099082 341087806469378770)) (.seq (.w4 212163943048354 38072769843634434 227790572046976338 325882513269165050) (.seq (.w4 94788006486416942 55664127223992862 216244403141153098 318840794938541266) (.w4 154182894240073162 341084241748891958 223427413729286234 344182588104186074)))))) (.seq (.seq (.seq (.seq (.w4 329961702381525314 299282990257640146 153197474148195890 239468068417634870) (.w4 29204629005991950 344176729978376914 82545017514402979 339111803734266286)) (.seq (.w4 33426328457518354 30902089978806666 10911409523461030 269305837582879150) (.w4 161637325487539754 133631918179817782 344183936723779902 329115701281329875))) (.seq (.seq (.w4 24982293651201374 332361738496312022 345300284805154146 163195024238379858) (.w4 214842327964914386 227511210257619030 10911409523464158 146439051249127662)) (.seq (.w4 103800827742322986 104779401654896150 295162285110535646 268463964132674058) (.seq (.w4 52989272914070270 291125680231351898 19215419609652178 146444338184259114) (.w4 226662657918046074 341083863761623350 223849626194352214 104789129682429494))))) (.seq (.seq (.seq (.w4 267296262105399606 83112679011588518 158966272360909042 274519017480462634) (.w4 139123467707556154 217938827780231678 227512653545409446 106898112276699102)) (.seq (.w4 284364723194896278 107033318838702526 345337638064822486 334331719790301025) (.w4 138700997451385146 345303608953081742 108299634100602910 107736692721781762))) (.seq (.seq (.w4 52708880441869538 33848721024558662 351846088251550 39759545298780174) (.w4 345587502151965334 214842693274894890 182473109564234046 223708927470013434)) (.seq (.w4 223849656254404658 105630045785104630 10910353257989654 299285250467365162) (.seq (.w4 344176729688965450 247206641890534983 50032179534693474 43276792742740962) (.w4 151504763079432854 55530845749055794 132825224564379994 0))))))))
def a14 : List (Nat × Nat) := [(88,5753826396758308796598122375593479962771038219),(119,2074169410765078034592752937668900226269921291),(667,347122412192105178953331857401375660073066),(1969,626460531584966659094021808204),(1810,5131957241663829519270570951393425),(2445,923326990562959425),(113,283149327210939036051905900973822493163550),(2344,623983743594419954275089719361),(136,5111674819364095275883018804797473),(1204,188587606374626301617950860809087185275271178768072732),(2449,343039023788949915012416344983082249871393),(943,141120324906712660690562940812127190855751577334401322140649516785444528007468969587257391671165807951888)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 299288789633667101 219209047178418138 54820419573320614 11611429210227006) (.w4 329962239062376746 106752685851977287 34130136138194122 40326163255591762)) (.seq (.w4 342343942874137698 19502564106768946 344741243122815054 214840949475576238) (.w4 223708927470016830 227512653545409446 329960714437203934 11611162774539170))) (.seq (.seq (.w4 243407213919044130 52989272896636506 83676672494209022 218640148634732070) (.w4 72833323210315854 99018235561548551 90425676972624358 52990943652940278)) (.seq (.w4 57354802371301462 87188572929072938 217938677453232902 54824083063773254) (.w4 248447372983208894 30188812180587958 333767172203286778 146864514878473770)))) (.seq (.seq (.seq (.w4 72842171025002374 11611184257110738 227083135074631978 104926628917355998) (.w4 214983456597942518 329960714437200774 94929078809428515 223711113583593210)) (.seq (.w4 64953011659282638 213429107896263403 28087533716308906 146438913852248494) (.w4 352966880069050 139401656921956154 35817693210812646 302381728704037874))) (.seq (.seq (.w4 109283602754643238 227790572224321494 217938690229472250 161643987152738522) (.w4 18648123381848374 227511210304930218 493799033870302 341082278797321062)) (.seq (.w4 227371915878269474 7962063015483354 227511210257613650 264490802391357406) (.seq (.w4 32581121567556294 17950633475768822 304064844970656606 139401377723655578) (.w4 48353203675669514 9078961992696818 70375218808198 146447202882094154)))))) (.seq (.seq (.seq (.seq (.w4 219201904647673814 322506884646508618 155726488296554874 216249711632392438) (.w4 52152969684517998 227364614354047514 344174470670260186 91129951482914270)) (.seq (.w4 80574924656019950 139403091500402358 107743590489854382 319827100085198814) (.w4 324470281586548538 155726973762471186 227790572224321494 218923814097718266))) (.seq (.seq (.w4 329962243555661906 227084870444319266 344183936778044874 28078050512241519) (.w4 70442413890635027 35819308119688566 276201575129613122 218923835468883214)) (.seq (.w4 105769198267205142 72833349136749086 34554332875621371 38494960797948838) (.w4 36803800280671626 45674174760161346 55669976820818322 21041197352945686)))) (.seq (.seq (.seq (.w4 52152969984409614 227086854656692762 227368346862819286 341080595333716294) (.w4 344176729879550002 19220736809700230 52708906038624855 89722904139859638)) (.seq (.w4 249037131080993150 223849626061053438 247214470369610682 70375218808198) (.w4 326441461122008138 156289923708126599 227086854650924890 70301474319405403))) (.seq (.seq (.w4 158965525236746230 218923839792943622 52989812989987770 140109046660275850) (.w4 71707449229903858 231164629647298906 227089070938326150 218923839875651910)) (.seq (.w4 19495374407404474 39905677325179542 214842714814614438 19220397409371378) (.seq (.w4 159636266821551570 139824891599068842 70019046104696282 272824103194004482) (.w4 55669976821472562 156153189198137774 239468068417638746 318840794938541298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54817837997032914 214842706211441594 218923835580684614 227512653545409446) (.w4 74246813264222174 80862047465178610 159246136752539178 10495235901427778)) (.seq (.w4 219201904533635382 228778856969082954 18936122264062382 341087806516695326) (.w4 324621314205459827 159244470523727938 107040702040057186 214983456553900118))) (.seq (.seq (.w4 163185695632593394 341087806469383262 62842069616073527 219064581732115042) (.w4 97046582708635898 73819860016106174 67767357741796170 236095604293174754)) (.seq (.w4 230600090561880582 214982082098960790 223849647663814730 80856674422950942) (.w4 79589830739532187 90284943756828278 309730495160719438 158119442215666609)))) (.seq (.seq (.seq (.w4 95920743865977134 100277086191290574 236093903486126538 30751143384261218) (.w4 324052536056292358 226660467635194106 219201904636269634 228772118277199922)) (.seq (.w4 109423975080858098 97890402885374482 104929794257265826 58591870081508918) (.w4 289715298877901710 83107181451478714 33575917604870687 18232795460731362))) (.seq (.seq (.w4 70383776760178 8655628272992514 235251754872799446 108302322713437154) (.w4 101691268750969518 313212897444824870 1763687602391354 324052321417626426)) (.seq (.w4 214842328046308062 219201904605993274 223849660548716618 227084870444328098) (.seq (.w4 214983456553894298 104929794257256986 245095931702742054 341082055554049394) (.w4 328420044299806262 214983456553896870 103795880108401659 278169168309691911)))))) (.seq (.seq (.seq (.seq (.w4 301390450465374482 14428794666291266 154178766777156122 227511210167313886) (.w4 336859431504025566 88173662133888518 324051346153085086 70641505731506)) (.seq (.w4 159245380780499226 14426170543643446 217938690229473566 227511210257619162) (.w4 227084870444324830 337322984389415242 69742630382274509 214982082098961958))) (.seq (.seq (.w4 218923835571378262 237749090505132986 268463963925973490 70300537998607866) (.w4 214982082087688490 87193855708436566 33285178494720823 245096472815667230)) (.seq (.w4 14856903909770166 81421496915395410 10915442586355958 54820127447388026) (.seq (.w4 107035612589657018 296888933787572294 228778857072630082 341084233109408174) (.w4 80861891835569718 268917323512613170 21470677115277681 285205024835308546))))) (.seq (.seq (.seq (.w4 247768359185351426 227367968905429982 27799908198976422 296890436970545566) (.w4 157098727309252930 252985829565605138 236088745234597610 33144183443229678)) (.seq (.w4 107037420626712874 228771955062937686 54683444306315694 159245316459923962) (.w4 77764567281406238 68049399623780218 152490831767471610 16539886862932694))) (.seq (.seq (.w4 16678412460696782 297739319956537346 268883831284236702 133631914059305502) (.w4 11611184369045570 214698236099363114 218783364379645914 227511210257619014)) (.seq (.w4 55664337684076510 154184848573539698 62245233690879454 221311682819984198) (.seq (.w4 55668366153550130 299848655692013019 298440443283838982 16960084979417242) (.w4 493579789205862 213575652095370554 31042346731119746 213605910246917142))))))))
def a15 : List (Nat × Nat) := [(1729,34231779218761638125650593607974502430),(324,29233422699468291555239985541590068075891429474320),(219,42373341332044089227692630052042842250),(353,2810068140524598553422648740384099696160030752),(509,2654069100542052764461955211343773958991626268),(2344,76169890453876483564314689),(2177,626464158878997390739603955852),(1638,474342074389648032952852408011366934248424551464760773867647596044168463645220912),(2200,631425892674240825964727918749),(1671,4616806917033303320273651628977787685045321758),(2433,745938829329537060794766620518442916257840),(1929,5131979530932393391819098042761289),(1741,1062229025902822280716809805897),(2396,507608009730228402390192169025),(949,4158319863949873930859354652155937),(1910,5131962198864484890445331047882897),(1517,355752201542484642555731265131967762330100749557032496160548407240639598802731019)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227227231417210805 296888933683370302 271805793273059650 223708931535609646) (.w4 105771053852596274 108300776732399539 71423436595458 31039134101474242)) (.seq (.w4 214698227749687362 223849626194352090 105774292151503782 163186704862875934) (.w4 87197166977095602 341087806583149042 89441454915229623 98166247348308146))) (.seq (.seq (.w4 319829226065955198 301811545961339958 214698231871380406 218923814097721658) (.w4 296888933792159826 329962209187666242 106613352664340838 52012232196161634)) (.seq (.w4 337279089701884446 133637175273654702 341087806570565498 34833977955492227) (.w4 6967629109462074 29062345313554498 163186704937324410 107882236440942514)))) (.seq (.seq (.seq (.w4 87193434810556662 227084870545376814 133640748853563678 24418974315354039) (.w4 83396056591040514 71147453967827798 280844890043912258 163188010661781586)) (.seq (.w4 159254473226256798 107035565155358646 217938677453232218 104926628922464334) (.w4 87193434810556662 161647298317061054 133675933225654582 133633468794608697))) (.seq (.seq (.w4 341084233109415282 329969544995477574 83107323221288307 133669890037057786) (.w4 70870810872317689 153897287703662958 342766606015857382 231024665306006354)) (.seq (.w4 133494462169291170 107460466452139890 10907475333031402 38923646055549858) (.seq (.w4 239464851494339554 217935293022143018 296888933787572294 109148482993989174) (.w4 133534985015076002 80856214704430509 29766774678850518 158963235788882334)))))) (.seq (.seq (.seq (.seq (.w4 231028749867752878 235673417600407970 107460466275061818 297311141763940650) (.w4 27233771332379494 182466761613574158 104926628917349370 329965602223497462)) (.seq (.w4 133494251810522578 269976880245581366 10492968180058422 72834852379234362) (.w4 71534783986602306 146159216750697582 223705435353717510 155446778737924170))) (.seq (.seq (.w4 71567566425202407 218783252550458870 232823226853169230 56367427880814742) (.w4 329259599803909846 106750228904612206 308144964857701406 170930324866011194)) (.seq (.w4 44550723152708162 278318113471530094 229197745183986086 67908657835870618) (.w4 79026696107793870 53552257200752638 70722750463673826 54819474425448402)))) (.seq (.seq (.seq (.w4 155451747954531386 107178527523409618 182473092372436946 218642339120621022) (.w4 296888933791766606 109148482993989174 133534985015076002 138556798195925933)) (.seq (.w4 106751839545790302 97885691497093834 138278600569065358 218920429511055506) (.w4 104786419814307922 318841121328660790 182473358509410026 60871384138848222))) (.seq (.seq (.w4 221734603750442794 493648785509358 52427916329032342 133496489377342834) (.w4 106615337161267418 33144419524972431 266909520791275822 341509709736120354)) (.seq (.w4 145174754411219450 329962307902181174 10485275840027334 52708090209042750) (.seq (.w4 226664285728741942 221734603750443214 493648785509358 52427916329032342) (.w4 133496489377342834 140146043761924314 296889951810162533 318841112929179970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104920405529788430 342770595096397266 140108660365004830 107459839162385898) (.w4 34982996381597994 107031467855118350 223849626190161374 227512653545409446)) (.seq (.w4 228779080259540958 97463400539852498 137997533502711302 297308277020363758) (.w4 239464851501556582 107035135676842538 223849626190161374 337278991039400870))) (.seq (.seq (.w4 299951048895306086 10911375282078546 248472050723791718 106751848179899030) (.w4 245102606183237574 140107393081739894 104926478594155998 214983456597942518)) (.seq (.w4 337278991026162718 140143427887503718 50744637051309921 131662091563243922) (.w4 218923839913789746 55664337575545790 237644395241836191 145312330763797190)))) (.seq (.seq (.seq (.w4 54685853943533586 107597827917156014 213435825218847810 227790572212653014) (.w4 105766883538573526 21329089042777646 10488140533793422 333340033298275046)) (.seq (.w4 5005911095181630 236088745239316058 72275617515508802 221734603750442794) (.w4 493648785509358 52427916329032342 133496489377342834 131701794460604634))) (.seq (.seq (.w4 24988156514468481 151649417585688914 107595478696011030 20759950040174274) (.w4 214703317262082310 223705530045372742 105774292261740790 23011230258237326)) (.seq (.w4 333339938808988422 5005911095181630 236088745239316058 72275617515508802) (.seq (.w4 107459839162385898 239464851501555970 337278990816576054 223847049218693170) (.w4 5035383354762806 243268010738124773 27796098486698726 131660072963342926)))))) (.seq (.seq (.seq (.seq (.w4 221734603750443014 297308264225774310 27233771332379494 107875892785250318) (.w4 217938677453232214 296888933792159822 52431275186791990 55664904525522290)) (.seq (.w4 254211107481784206 254284138111245110 88039100830783645 251851936631949514) (.w4 10916885596407026 219206843725582162 223849660549634098 105771204282484178))) (.seq (.seq (.w4 133493783467596858 5034618966975650 5000606810185009 337280592940437806) (.w4 131667679266671022 344183597448105870 39485191555678351 232819434529298390)) (.seq (.w4 54115628067129506 295163762462365770 273952644371122950 86063695241091638) (.seq (.w4 57633618585781746 105912431136409178 64954794019724182 30192402518575610) (.w4 226660918319318282 219209047136606518 227511210257618994 337278990820513758))))) (.seq (.seq (.seq (.w4 153335192303901030 140108187836416142 5041868858527442 154748176432176689) (.w4 10494673375789070 131667679219486746 52428788319323694 344176729978381682)) (.seq (.w4 161644884599284899 296888933901343030 139370231887763778 52706234551705034) (.w4 14993518449328154 52146518940255178 39345858520619010 492613453677666))) (.seq (.seq (.w4 4156461043220502 272970110392008830 155726376891384358 214842736180006050) (.w4 341082871666252094 296888933786654806 161643987045652802 266878216069391522)) (.seq (.w4 342769642655516986 111816267461895670 318851201713897770 52425309488349198) (.seq (.w4 227511210257620138 83113738828355550 242705288651541642 53271559805144190) (.w4 221733521451190222 266947243496249910 0 0))))))))
def a16 : List (Nat × Nat) := [(1516,631412291816039288171085979790),(949,347130055597928943273609907815569196269598),(1899,42041338524672446363116608801222082590),(1917,82088550770121610363924706799188582446),(1806,5131962198864042159580361823690796),(1034,10425475487314616794632632517771298),(480,9898865732277372361349026821578792),(2344,7563818154845557825601),(1148,62265693997302456825487425),(1106,61963868235659332809203777),(1896,2019397308425416844360285254901777623857029857513840871951011327570375241432782498783393501806603)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 341502794950315097 318849852997566762 19499450024526818 155727630980942982) (.w4 217938690299730218 104926628918270022 228775348096016630 155771718887084530)) (.seq (.w4 53273608323276321 221731940903223366 318981966213222942 297314543416314862) (.w4 34552258166203238 70392366956574 325455559937425526 227367968916709746))) (.seq (.seq (.w4 104926628917352534 228775348096016630 113786605225185778 301294281856853154) (.w4 270431338041254829 71848689025485002 341084873057306930 105767424601036874)) (.seq (.w4 318840794905255154 214983456553894210 308961542478043462 230038420512901618) (.w4 82834412392356242 94225451506927862 327990286728209879 163054780671263578)))) (.seq (.seq (.seq (.w4 105913526451641226 226667455245132642 218642339120617686 296888933792159822) (.w4 11332595680745794 341086496550227106 161641757809380254 159216854976111778)) (.seq (.w4 220050474266076238 83677321054849986 162767881090834218 52004097576210974) (.w4 228072029861518218 217938677453232454 104926628918270022 161643566150525174))) (.seq (.seq (.w4 113786605225184190 341086496550233250 89729697843619382 249072701975108518) (.w4 249039845428241873 230464661853245978 1486310069836162 260724136523926398)) (.seq (.w4 318840794905254646 223709185062803754 218923835571378250 161643986943154394) (.seq (.w4 301253299106286526 146437432100852254 214983456553900938 344183597429752130) (.w4 321523031260243422 223427589689772342 334715751103142106 280703057400764802)))))) (.seq (.seq (.seq (.seq (.w4 260156479284117546 223425622824131318 109424988633500278 327712221738246846) (.w4 154185488509501510 228068572371427698 218783252816533830 223849656254404658)) (.seq (.w4 214983456553896870 344183597474322790 255617936925199294 218920416651577006) (.w4 20762225450522706 79313853344457074 88175526165153798 111256397102914254))) (.seq (.seq (.w4 10907475422681830 38915442688073986 239464851494339554 217938690230256182) (.w4 329963974432069850 258184522408201150 344182588104182946 290801527385168194)) (.seq (.w4 52708317603371130 82826471019716198 228775468346841174 259134578744690202) (.w4 88033272710235826 72130172592129522 228775618670042658 81706857699444274)))) (.seq (.seq (.seq (.w4 88034797495848114 10907475426217066 161643987049581474 88175470329794890) (.w4 104923270290416802 214983456597942518 327990286558207955 114359609657197402)) (.seq (.w4 55810980551926074 217938677453232426 161643836725467206 88175470426000318) (.w4 227511210400359586 499889194735582 344176729938010982 257733843934578130))) (.seq (.seq (.w4 52991154092313206 243127406372657578 170932596729650086 214842714531239938) (.w4 280707945158345970 272541558796520634 218923835572164822 296893610885188734)) (.seq (.w4 105911791333087554 286621625284500118 105767695028915110 329963974421975370) (.seq (.w4 27946425770288694 340664958554406914 230179608923538262 262971495504219010) (.w4 105910176478989418 39900437528909826 112528368937926670 113787859451054538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 329963974364040126 218783252710627290 223849656254404658 227512653545409446) (.w4 36951932900841438 39055763302588334 27796459282038802 227227227122111182)) (.seq (.w4 52431361076959202 146721600034509326 159532873131170294 270678308630373942) (.w4 261845397914061062 71728132464254 26389110167765006 270994696167686942))) (.seq (.seq (.w4 14852737935285734 324612711404733266 139686434820785682 104779392950272318) (.w4 296892421309405510 217797905597012290 233835931804178790 103804306666759666)) (.seq (.w4 227090007162816942 268605297411073590 337981106282236822 343619384750834154) (.w4 226658775117006066 106611308365420622 313212897470777658 139682010893195622)))) (.seq (.seq (.seq (.w4 219205568193831946 158406603918352630 38915043221086919 227649821850928166) (.w4 30338486151387466 274652509246400050 37365818229982450 324615279941194286)) (.seq (.w4 214842323749505554 219201930418133318 227084874727233506 341788126577231314) (.w4 329969545109246478 47081677677367794 274652509514180114 36242645588575474))) (.seq (.seq (.w4 343619891586213410 163748069880823838 227649804617327474 227511210372176202) (.w4 161784380938852322 233835931804178742 161647414380799474 146719770261004662)) (.seq (.w4 301435019334853318 133913487609896601 261845346251510138 44543430128370594) (.seq (.w4 108163488009625214 80573155080865822 227649804754161538 52431695981386062) (.w4 162632598340436522 227084874607437278 313215757866832370 344182725589272086)))))) (.seq (.seq (.seq (.seq (.w4 80721235929179298 154461066651439662 161780403809755510 301435019239040162) (.w4 33566696279311101 313247377690788630 271561739171857317 313215994112445046)) (.seq (.w4 29907169702777390 87191807086760374 214983456553896930 228775433986185206) (.w4 19493742224019958 344183936933499406 318560801726960115 108157900143532622))) (.seq (.seq (.w4 238347520261295094 42011340759303106 211129855312898 272960481075855478) (.w4 341785923347087682 214842323864453674 296889023990143302 215827503450626370)) (.seq (.w4 341087372731418066 290979590237169206 291407163822117242 108300798072135134) (.seq (.w4 33426495702506150 774058374923714 27233543687831566 14567251341148910) (.w4 163756273320137142 227649435110937294 227511210259585358 162628814459181022))))) (.seq (.seq (.seq (.w4 291122635176216082 161782499592571310 90432844112042294 99017015927972414) (.w4 57211406120716774 254249919954355806 54685398589444390 11192893215936222)) (.seq (.w4 226660922609565994 223708927352575042 52431696090175538 55664337694429710) (.w4 161641762263863798 291369111728628898 317299756440947718 233980831278502390))) (.seq (.seq (.w4 314338806137003487 43988151055878150 82830701520951622 89024229052949223) (.w4 228775348054071594 89441454915226083 106610496649632866 58477201777920495)) (.seq (.w4 76076736635539702 53270782234790586 89445440821070290 107737831109892490) (.seq (.w4 33855949476922270 44543434392274006 30615237995726074 51303077287632350) (.w4 146718834008328498 268921296552797114 0 0))))))))
def a17 : List (Nat × Nat) := [(2421,23112693312251789670671332129733321136013078315146),(1769,190835761457851819809585530021925913786474243340517514),(2140,133595637962187169363910813),(390,2308406190663048916218557603413013765220974620),(625,631413500741723781616293372061),(2344,923300602283892801),(265,87733591531250311478618354262487597086),(2225,30907147352505578265970310719797018656),(1148,923291254824378415),(1705,7563818145498098311201),(632,89395714710923014317267056215794532425),(635,42041298039091074419578176666399490207),(1910,640596902351119100313918159126938377517698782817364469190510974625704599898229960266573377972102542799316211240536481824)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227790572211477977 217938690229472250 228775618671089742 227084874578069934) (.w4 19921679819542862 162623767827649070 268924225746314718 321804120472224505)) (.seq (.w4 14576739049473490 27802214724608246 51344068748972470 146719748593097529) (.w4 27797219683541074 19922560285868446 214983456553896930 341082265912678446))) (.seq (.seq (.w4 227084874578069934 344183597474320718 308435213432101542 99017015927966710) (.w4 52989273126537702 159527693303219034 146723094676314926 163755208379278110)) (.seq (.w4 154461616352337458 226659423879367086 223708927352575042 161784724542265394) (.w4 341082265912678710 344183597474320718 318560801726959951 108298800859126974)))) (.seq (.seq (.seq (.w4 281271715276852226 39337500268894838 493893355373738 4151758054162454) (.w4 242842654272454782 155870249435071046 215825901276434930 344182588313769954)) (.seq (.w4 214561261203691486 227649830441129946 341080595333847370 224131303072900663) (.w4 179800909622090082 107181881949623290 10911521192610722 10489506295648014))) (.seq (.seq (.w4 344183936775561622 105630428025526226 180076384725542251 321660578420565354) (.w4 60175616568924798 135600903023561634 10489506336932158 299559746155774346)) (.seq (.w4 160378303144465382 53130027559356146 52567060445071238 228207475948324694) (.seq (.w4 214982082098957926 214564804499931674 107462050136958430 342204214501385334) (.w4 238625803865752342 107037777037427226 214985745654677834 71543448869186)))))) (.seq (.seq (.seq (.seq (.w4 260019439833129282 344183936775556710 321660577314084818 338828735246439286) (.w4 107174056307400466 214558864611939302 223006042095322638 226666149822798178)) (.seq (.w4 53271246082214886 52567060445070822 261844328474648231 173602988589648834) (.w4 81700592642626554 29907169651657690 168675544393257886 62559782895551002))) (.seq (.seq (.w4 13863662693582806 52565454097810906 302522195788236262 135606039830925466) (.w4 226662090979872358 182473096667142454 344181463042693086 11611162774539170)) (.seq (.w4 80856084743291198 179516140424202554 60167696550273058 53278096814843382) (.seq (.w4 129554087286874298 107178527523414594 344180088505440210 105623839355240758) (.w4 53271047651298262 228213561916334054 226661695827153930 260019070468954066))))) (.seq (.seq (.seq (.w4 143345098604316859 79175090660153298 335168293669242338 83108740367590402) (.w4 58479744363570487 96623649740234066 53833946929367886 229614833651877354)) (.seq (.w4 121530843669403990 321658517098011514 52707935344592950 78604655430279594) (.w4 182472701541418538 228916506521442270 274652509454239931 71994430393130))) (.seq (.seq (.w4 253118840356931046 137153254607495490 78605630450110510 341509950436084718) (.w4 227931309700880682 341080569551983682 11332565736299742 11188984668815670)) (.seq (.w4 18938024802585530 221740681239496891 62560508918434798 53270773618647298) (.seq (.w4 53130031794291682 239471801005047822 155026198428192886 226666557809559738) (.w4 214982082087685094 10910353271233758 18929799932477738 176565639816323107))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227086498172965638 78647575172945874 160938723469894037 344180470787413982) (.w4 342775383987561974 214560861710390190 63650211982678338 25264245353941982)) (.seq (.w4 229337022397094998 92678893890636630 274652509300531050 14425594767934694) (.w4 158550012889080130 227931309712938962 19917578217393122 335591601216357978))) (.seq (.seq (.w4 90714564801137006 108022793428469290 64530979622685310 228207458767931306) (.w4 100317205557745962 27805758179975573 10485288839223262 100280005910692170)) (.seq (.w4 142222398255734954 107457648698270914 226668147052848642 341083863761622994) (.w4 11332565736299742 78608868725555510 149991332567130146 38915262021829837)))) (.seq (.seq (.seq (.w4 492583382090722 170794174374420802 78606463678483974 214560861578797090) (.w4 344181463042693442 293763156261273930 53980916627868010 60167812508354346)) (.seq (.w4 53276103682754802 168537504119329774 227086854793530978 214982082087685094) (.w4 107461162136667647 53559687495879118 53130031826798058 239471800782094350))) (.seq (.seq (.w4 130116186754451698 214561218200146406 221775032428205122 125187660266936829) (.w4 64389018026973526 182472701541426178 284468237207148510 289715582385982190)) (.seq (.w4 91833906284792862 53551961022859050 53409879027942906 228214979255535094) (.seq (.w4 62278926428213098 83108255262639578 214561218094241950 214982082100140358) (.w4 53979812761640158 234401566299035807 53270206700134658 228213145304498190)))))) (.seq (.seq (.seq (.seq (.w4 145737854688364786 53979593642806686 214561218060690922 107034152186876994) (.w4 104789563665229278 221767451620475190 171914074267655061 62560405665685266)) (.seq (.w4 52567077594925014 54538235606533606 148272035945060694 155027572663722082) (.w4 107178527523412126 341083863761622994 10910353271233758 289427222486647082))) (.seq (.seq (.w4 276059076804515999 228215069451167326 168537504119329690 227086854626808262) (.w4 214982082099746770 345580905035371287 161220202704085314 260019452750927838)) (.seq (.w4 24284717110362666 63515293954147166 245803355692271230 276059841217368890) (.seq (.w4 75494913279502 214563533308896862 55521534251309378 228207458767931178) (.w4 90711871977494826 2885660978680598 297167213107675658 214136926841144094))))) (.seq (.seq (.seq (.w4 244537929598179274 19499085151672630 264629126219630122 160936296581499154) (.w4 299567468737007882 248482483199347694 53272208379026214 214561218255062502)) (.seq (.w4 260022918789928002 19492483597667234 289433411683821034 10907475333415450) (.w4 81700003132057142 345582519832741614 336436889416828710 123502718868459122))) (.seq (.seq (.w4 214985767172905022 341502713309239250 18938024990544662 344173860642685258) (.w4 345580905035375019 138841872608731458 227508697804246398 248438744344239326)) (.seq (.w4 302524373379514370 303222661861281930 214977108475840226 260022918801594322) (.seq (.w4 11611162774545974 171952793388646938 20338308726985281 171779237825940418) (.w4 153192034 0 0 0))))))))
def a18 : List (Nat × Nat) := [(2445,112706452004929),(1961,526791003121058828571847596905194006347849),(134,3529540407435886440111491879804961),(2352,2312474498584313567328047456428065),(2056,3529540407435886372544302792679457),(383,280426569449957546066553463951248396107804),(602,4594300633309480189921475850518513340874563628),(1575,3793241447983379445251346964946977),(1746,5753810052736924717650916801261743628678791184),(1221,3529540407435886372544302792695841),(1168,1015348270954696922383705035038538492518735497784030506497687579408016468852621328)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44122828320608833 54535778934660774 166853434495665706 126320797256716018) (.w4 221737159350752006 227086854523789346 214982082087685094 104789563665229278)) (.seq (.w4 11611162774536514 98454554324861246 289463738365190118 116893030679649173) (.w4 107460797131989026 242984616100957190 118150467996158482 19502563875423718))) (.seq (.seq (.w4 111965904297859414 303081765431086350 11611420778105998 226660922609959210) (.w4 227508697703848246 214982082100140358 260022918689393658 327576778800211510)) (.seq (.w4 135601345277371487 73116297088012894 80579816380237526 287038473391244814) (.w4 327571651902772218 108026328360753382 319827100059372530 107882236440942930)))) (.seq (.seq (.seq (.w4 299559746147647670 227085407344333262 53272208154888150 52708781714376166) (.w4 214558259022595542 214982082098963934 338792199065118262 149537719797614394)) (.seq (.w4 252560211055935618 282956004076617974 1768867349203742 80715404302684998) (.w4 335456657703242714 52148735013882590 302517110369879494 70877706131778))) (.seq (.seq (.w4 179237126521954626 53271108678654262 52848543987467750 52567060445078850) (.w4 341083850827569494 344180088505440554 339116939352443878 104507938428750786)) (.seq (.w4 319835058456167250 299559746147648026 9897162969914590 104647632178324210) (.seq (.w4 315050713926670358 143067913994699546 10345032180508074 34833587077709830) (.w4 298720466564874770 319835938824331522 33425731257181030 260021651574424646)))))) (.seq (.seq (.seq (.seq (.w4 29910674299360230 160379600177660326 344178761402488798 336267041980749778) (.w4 105915269295868858 107453336596194418 7396442850266098 70162004042910494)) (.seq (.w4 106759647898962194 180079107729727542 327569843532531146 335590420196033362) (.w4 100559527528171982 53270747857880562 52567090480480510 228775773085959654))) (.seq (.seq (.w4 171497861872163158 226662619232277478 227508697703848246 260022918789928002) (.w4 156537151562786358 80436381625549518 282960797119482842 319690116329966302)) (.seq (.w4 322507889618003446 227649843370068994 249884330671411654 53130027592910066) (.w4 19499450139089238 214555901169958926 214982082098964022 313354107556504447)))) (.seq (.seq (.seq (.w4 68505636831828906 284504112009519273 145733916237046070 32869846425340894) (.w4 287035003300676678 73116456011501418 319689888499572542 107034152186743766)) (.seq (.w4 2332010572094686 274652509434086574 161221722989860766 108297933545216958) (.w4 44550370976007394 53130027565000158 19499450139089238 214555901169958926))) (.seq (.seq (.w4 214982082098964022 335307922891119551 249884248883405866 274656516638575618) (.w4 227649443882140202 42160720000522574 52434444661228786 45393108072438719)) (.seq (.w4 27097208753427190 34841429687998890 100566008648500750 37935597351150994) (.seq (.w4 337708581987359470 170927300993553030 73600725617662 299567052052568406) (.w4 155027572663722390 493798873963454 226659604093281126 214842323751868726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 227790572224583998 260015802029118530 3836976697255478 302524373311881218) (.w4 129695065269801738 228072030009758158 260019457057953746 41448086137377547)) (.seq (.w4 275212684832997826 43983765898723430 19500523988916986 227649443882146130) (.w4 322510458226415950 44544701411033154 274685993069772814 155025871979487637))) (.seq (.seq (.w4 18931071391702654 341084246043596766 68617261900736054 287880476177537426) (.w4 105766750143324202 64530343928469866 53834105832539626 182473070910047734)) (.seq (.w4 213014891360655326 260867051742233742 27798877423600474 227508710770672030) (.w4 294218593738069927 90707151906217878 180076509089045702 228914088311200990)))) (.seq (.seq (.seq (.w4 72275630367114798 66077872182593322 129696559858910714 214982082098960338) (.w4 90430835190308779 165445896291033594 19636176260238230 260863435408351590)) (.seq (.w4 285207855471461210 227227231417207838 11614109212416318 49611139334342190) (.w4 53270894115618818 182473070910047718 61578043500462870 143064220326366990))) (.seq (.seq (.w4 179229537274888502 104779380176394550 160379600255255066 214983061460952542) (.w4 90714082840385858 30189099805512566 27101541344448666 34841614534508554)) (.seq (.w4 297318391926690630 224549941934629374 331510450522890410 27796098677675002) (.seq (.w4 227368346862819286 38498646161555786 335593435377500162 107173201601956206) (.w4 149535460590297446 64536073373159394 129696559858386410 55668237377018154)))))) (.seq (.seq (.seq (.seq (.w4 11192768535792910 104779380267095014 214564710171476506 248190571477246311) (.w4 297308590641447902 309419329034323954 179941582775197674 81282906978059778)) (.seq (.w4 279864142836992274 300831528945649166 84937090766934942 57493173173421866) (.w4 53270747857881046 53130006074426438 228212823184310274 143064220442239298))) (.seq (.seq (.w4 160374325960183054 214557571826784554 107034152186876994 105774726083716574) (.w4 10907501189988890 300861907192316202 308290611690542057 228212780259942954)) (.seq (.w4 227086485259624598 107178514627630146 106898683636590134 105624333280287282) (.seq (.w4 214982081987680554 72833314576441127 176555422068708022 50041250454381114) (.w4 493412317987922 85221593657186966 52849604838892026 72270669577259458))))) (.seq (.seq (.seq (.w4 228215069451945570 142927915359995370 226667141832708550 227508697703848246) (.w4 107881845556844870 104779638074189278 11611162774536514 135856278704685374)) (.seq (.w4 260019057471463398 228207458767931122 135501577646577962 149817524077141901) (.w4 93100917501005578 226664689335207402 287425270773650498 82832685819697542))) (.seq (.seq (.w4 135464018110386154 107460797131982750 271139844535815170 44122269939729630) (.w4 299567051851235342 260019465648019410 19916053475036094 53271108671703046)) (.seq (.w4 53692994694088166 214982082098960726 145735548364033803 260019057540271978) (.seq (.w4 107594924646240011 80863941352033906 297315338161688174 38915442449254602) (.w4 46629858 0 0 0))))))))
def a19 : List (Nat × Nat) := [(486,4772688905033157618207024215505194133755142282),(134,6420196583469230923841),(437,22107520646318245162742192411735203735212093153310),(2137,48965702056497776832290849),(1993,12535020638172050225495087994307088400579463190552244763069456791699144715),(2192,510080263031340310804518412321),(962,808883565120737036033668856897088388031474232787353307752024869404696),(355,8226966852752869888614021059706291305860212241893052841751390635772355518670087495708)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64387416004298125 122662966969174322 218360881235037566 214554908861732918) (.w4 18939695843970042 11611162774539170 106618064425124158 147705873202056971)) (.seq (.w4 260019057513931306 214982082098960726 94654802383118891 140671305290942770) (.w4 53271344868303402 214561218255062502 105772157651326018 100425485021185582))) (.seq (.seq (.w4 72833314598749990 307726338775524678 344180075550412554 10485275840021018) (.w4 46201215819776318 50877373009693714 107037798625510318 306038694900763682)) (.seq (.w4 275924618618935674 214555265246368614 57492962750303166 307727802485147434) (.w4 307764250438076686 253546709215547977 214561261211552686 105770783231514958)))) (.seq (.seq (.seq (.w4 66077872182593542 225292408629954042 62981037602965153 915263987456258) (.w4 234400170445441918 13166572598403626 215264768046465118 351850263549934)) (.seq (.w4 134904607361277814 242280799568856130 36522011900840942 297314543468743682) (.w4 43981803033665050 34974689686133498 13863817317647110 241160994183774222))) (.seq (.seq (.w4 214561231209177410 227649830441129946 107034152198936906 105774726083716574) (.w4 10485275752991650 55668662419259722 19918488525939266 53272208154894694)) (.seq (.w4 52567060421871078 228207467358128590 241195431401429290 228634889777776497) (.seq (.w4 72974039226325634 33576265497119666 107180666206224782 84937142305098722) (.w4 158544841723418574 90714082655049682 30189099787948414 133072133546508686)))))) (.seq (.seq (.seq (.seq (.w4 104789563622890182 55662018105245994 19918488525939266 64529742630297958) (.w4 226664689335207402 43248953997595714 44122033708139086 239464838584534086)) (.seq (.w4 145738215696572738 341084246043596766 18932420172258526 135469249268613418) (.w4 43242619000783414 44122033708139086 239464838584534086 138841872608731458))) (.seq (.seq (.w4 214560861591509702 344181463042693442 11611175666912190 300826989223551554) (.w4 284649694244799419 108018124766649122 52989298720054946 29766376330690962)) (.seq (.w4 353808728654722 259175285319073798 44122553407965514 43280748373940966) (.w4 34974453434097922 27796098479751942 182610634324777622 19915379155340726)))) (.seq (.seq (.seq (.w4 214561218242743226 341080595333454142 10488140584134198 308568642158788938) (.w4 43242618846773786 44439208651858234 177119793471102737 70586398187655846)) (.seq (.w4 84936695622207218 57034832498853338 169101149633709570 167558156967772531) (.w4 58617561499771390 63685665554630974 252282253751294190 5569247866326014))) (.seq (.seq (.w4 214291149948346 34833587308134410 228769107307206610 64529892970792494) (.w4 52989461859075562 52708781714376158 227511382058403286 44122377294119262)) (.seq (.w4 11188963188614402 109283280360244114 105914093264773390 260021651574424814) (.seq (.w4 105764577114006082 226664689603379738 135460857091920962 227227227242826658) (.w4 135854560637688126 287602212500767090 238762813367063194 57497811721193046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52708021242103274 81706651615069654 13023330956412430 71426459408736858) (.w4 108018910986963894 297311223593902250 107180730659970050 11188976166705106)) (.seq (.w4 70583984368064874 53271344866461282 52567060445070822 228207475948324694) (.w4 38498263797668138 31737285122786622 299559746153153090 33575308009086174))) (.seq (.seq (.w4 341077880800739658 54115304837587302 165899479251486222 71426116025917609) (.w4 259170852971939818 228772015077787978 165863280280312170 105905580639591622)) (.seq (.w4 214563442835653870 105774726083716574 11611162774932386 308568642158788926) (.w4 72270454795862554 53130027594090282 53692994722531890 214982082098960726)))) (.seq (.seq (.seq (.w4 151786001827005315 106754304852951898 54544317521528406 133071979049453590) (.w4 260019057513923458 10485288724932150 55670857147547978 33570024896406082)) (.seq (.w4 72270609436968918 53130027594090282 91832815371225454 228207475948325562) (.w4 31637311240345898 54114919353749593 54544918628728834 147708441590827030))) (.seq (.seq (.w4 53130027552801666 182472701541423446 344181463042693086 10485288724925374) (.w4 55670857147547978 31631774875198018 914800118792245 242983735386244330)) (.seq (.w4 297315561476522210 34973298071372898 239466191499231234 214561231138527198) (.seq (.w4 243025401043949530 64255796995493489 57212282294046318 124061747453305438) (.w4 72833314750005826 125189739068067398 214977477797942342 341084246043593702)))))) (.seq (.seq (.seq (.seq (.w4 11332565514266166 11188984668815670 18938608951435622 67027194154389258) (.w4 238768126377924846 333480684862216835 141800306001907638 54122903892729834)) (.seq (.w4 333337722588565394 64529970277583214 12315223909664354 71994438385798) (.w4 299561966659372502 137152704771594582 31599274969337758 308568642004779962))) (.seq (.seq (.w4 214842323751868714 260022918789928002 104779637852153398 11188984668815670) (.w4 20762345716425062 502951433143266 288730265288117530 341080526420647450)) (.seq (.w4 11614040410098622 10488359844651366 44122377484837270 260015961021677570) (.seq (.w4 62564743703497994 53271108636444878 308576192643663334 226658070840944182) (.w4 340065768637928514 287600610782323322 214556674038500630 21190511900526723))))) (.seq (.seq (.seq (.w4 287879337845660282 355028638302978 227367968738057090 227505601214356702) (.w4 227083521715799602 74944333948978986 335590179563440194 228207441587538286)) (.seq (.w4 214982082098962854 287920264589413350 94654617484336853 253125351694475222) (.w4 76640348041972718 81708482297667854 114775027657542938 32159484623264966))) (.seq (.seq (.w4 288726472833043394 101826375381223862 100559587632286146 53833998476183758) (.w4 53692792818697690 55802416329852374 111960054552402262 338969691992296714)) (.seq (.w4 11611184519389762 226660922609959210 214701586263513398 227649826146031578) (.seq (.w4 341080595321787458 18932420172258526 82967758274986315 180083578615567262) (.w4 344178997563165666 300868113620739550 0 0))))))))
def a20 : List (Nat × Nat) := [(315,702382684761121249816696586171641166659618),(1841,1718903135059937592064517457390835875347408634094559599047584739573790),(1696,41292149567954818117161725687258091097875028443160),(82,5977258543570628386849),(2137,27520971950245998393754553612904499675000805889591364756709408)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38072778499236197 300864858036181318 149538973769473977 107743727862883430) (.w4 294213345087391530 108017643698726018 216250115199270914 129695065442033986)) (.seq (.w4 214561231138525646 227649830441129946 107881845556844874 18939695768479198) (.w4 493798929796026 264631668690985830 100564660202572514 158542406377474298))) (.seq (.seq (.w4 34557974780518658 123497148219070806 160936623012385222 288589347593856130) (.w4 327848587114126014 322499969639056626 214561231138530150 182473109564234046)) (.seq (.w4 105774726083712990 327886352519856666 83387977632912245 165439144568753118) (.w4 105767488836927826 21186340320807866 31879220833093954 352670517365698)))) (.seq (.seq (.seq (.w4 298721918548509802 108164355551336690 81560430634406726 335597171990267622) (.w4 100559527528171982 53551462588811270 38493328759391738 53415269177820086)) (.seq (.w4 71990143288822 302524373270209854 228775773137734278 180078510586663930) (.w4 52004101871183150 107178514732747814 227509088646141906 260022918789928002))) (.seq (.seq (.w4 11611420560926262 25121781263541351 80435612892992326 82832651284449034) (.w4 149535430452387770 228066485041042334 214981407859743050 227085407154018626)) (.seq (.w4 341083851027321850 25263810549091318 80440088313662482 94793654318991670) (.seq (.w4 214559788029907942 106193043029002479 80436867002733354 97750812368243542) (.w4 27094962415805382 107737830870941706 64530640324206850 319827104111463210)))))) (.seq (.seq (.seq (.seq (.w4 47227733391246826 53133892975789126 1759220852523426 216250115302949690) (.w4 179233557536514370 227086854655512166 227509088646141906 214982082100009286)) (.seq (.w4 260022918689393658 103794475433666102 16959252051725242 11620573038183534) (.w4 72270712695194083 158542406424137774 226800083863274354 72973691447353014))) (.seq (.seq (.w4 339954708214648682 19921705707575958 14286180106961378 226667455545016334) (.w4 182473092372175158 105774725941237726 14330044577284634 96203051983903781)) (.seq (.w4 82974118950930950 72271592982776766 66077872182594382 53692994718080870) (.w4 53411511148157286 214982082098960726 108159814882531690 106194176900402162)))) (.seq (.seq (.seq (.w4 176698414160478622 335597171990274582 81982179065268686 52707832263936810) (.w4 8937206335735274 53130006074426862 228206724280549378 228775773367640386)) (.seq (.w4 129693961521140730 52153459478041038 109424984235509198 226660948674544022) (.w4 227508706393787366 341080569551983682 11611420782959838 308433204462658663))) (.seq (.seq (.w4 340102472210651862 241760799319328270 241721002351856357 18932527260176538) (.w4 337699799034958522 39905677266591914 214842714791018510 100558689989763970)) (.seq (.w4 53272165207050730 182473070910047718 107594971736643550 299559746147648566) (.seq (.w4 227085407344333262 341083851027320422 107875639371176266 27937308644909955) (.w4 94796733884601246 319831437998629222 38500681743927302 55661678892615142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 168683021833148758 226662619232277478 227367968905435446 341080569551983682) (.w4 18932420172258526 493799137807238 298408421083128678 176556100717708726)) (.seq (.w4 262976323060571114 168542099698295098 214557571826782662 344183936826283990) (.w4 39909083092683710 319826296919228430 53130027587930118 214982082098960726))) (.seq (.seq (.w4 65943133728902178 63409258725049986 285769997930792762 147709154584889018) (.w4 105770783231514578 58586488221669734 65098958950960014 165720241787963698)) (.seq (.w4 147706075178012834 228775348054071250 77762862301546030 54118896696893422) (.w4 64531409125580786 67766932496123370 164734834339285358 197953304552511442)))) (.seq (.seq (.seq (.w4 199360740556478838 198516302742623798 199360713712834038 199501417916732922) (.w4 210620061776288138 207523785473595206 205131166564554482 200768222818932406)) (.seq (.w4 202316283649136242 202456935239718470 197108876401122650 195842208884135386) (.w4 193590336026514862 191619959648097650 189227349329646906 186693988637152494))) (.seq (.seq (.w4 198094966476704742 52567060448614354 200909699064993378 205412611474397142) (.w4 207664475714819802 210479315678861094 194154303919036158 174726526130492603)) (.seq (.w4 189368048047163362 190634749982348570 192745859553891642 194716235932308850) (.seq (.w4 195138504234177966 193449594242667930 191479213569676654 189086607546193206) (.w4 197953361377924351 230041513016890938 209634916519451006 206679334773135154)))))) (.seq (.seq (.seq (.seq (.w4 204568199430870754 201331147001894558 197108876318152262 189086809443079642) (.w4 203160738644039242 186690264971941498 188381635870528074 186553762249250002)) (.seq (.w4 185990859539814074 185427935355672282 184865028351399670 12038688298177754) (.w4 107737831025612562 219486953034683510 216812712948991030 337708582108990466))) (.seq (.seq (.w4 38493144332180662 20339863687207446 262976322786102210 299567052052570426) (.w4 214842328158508234 183599009471207750 182753214404957274 107882227809327386)) (.seq (.w4 209775606767359486 211324410625726302 327851146760625374 39899483834876002) (.w4 11620573038183666 100559141171700610 53130027559356906 52848543987468762)))) (.seq (.seq (.seq (.w4 52567060445078850 214982082098960726 18930890943178294 207102148552627810) (.w4 201648575049439594 65098958988838529 60596209809426186 94653170295571010)) (.seq (.w4 251430050635913618 227931309700878382 72271928258927838 58900260276471594) (.w4 226664689334945250 55668658314089538 80574085898667922 138844312075044366))) (.seq (.seq (.w4 297311223364918298 104358022289097686 145734792605926458 260015802041047366) (.w4 53271048753317106 182473070910047718 327854526944319454 201612944151356982)) (.seq (.w4 11620573038182498 18932419940386350 297280601526569862 634497698831086) (.seq (.w4 248199629563559942 30195142868796190 214557601718636591 352669462665178) (.w4 297309483928847086 47022874 0 0))))))))
def a21 : List (Nat × Nat) := [(2181,23386869886714391799923721442727071798456612798537),(2329,48966845763637546079232045),(2272,401136401012304194181226111041),(676,34230907003339695053112284536048787521),(1432,26919828505487981275158395534661132322),(1825,31073990513350519854965742767882969153),(1035,2074142187677243697540156021346186322845712416),(261,13429788191944845369388),(358,16991372786479057400128542364747087262954780180509)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328840543965348921 107882236440937542 138803888845685594 106750237760357902) (.w4 294212524776819306 34560126609720678 234962776555062010 30192638840734742)) (.seq (.w4 153476453936337306 201612995652818890 227931309700876946 327848557117381854) (.w4 318840794942866606 53271293566452042 182473070910047718 231165685177882590))) (.seq (.seq (.w4 224554529188811754 165306503235836134 214561231084393454 165334661153365214) (.w4 338300269609164693 338267718276943853 109149427890195462 341080569564043218)) (.seq (.w4 228207458767929882 239468068599698498 226666703666877178 493799033867262) (.w4 107741103815336806 299559746147648570 11617790219459806 88844919417674058)))) (.seq (.seq (.seq (.w4 99578771727124650 97749978969213238 169101098282193610 72271867907348434) (.w4 53130027582425898 52567060445078850 214982082098960726 169134555890387942)) (.seq (.w4 257766218306626065 143491904666669766 322643979952262046 224547837379937334) (.w4 337708581937813734 214559345488634178 107034152198805830 327848557117381854))) (.seq (.seq (.w4 53130027566565334 228207475948325426 95215471604865322 108023330218511298) (.w4 227362630262657786 318840794942871514 49720563572212042 39905677267633286)) (.seq (.w4 214842714791018510 297308861356868743 242570907399422746 227790572048557186) (.seq (.w4 170932622622400918 214842714531239938 40753233127736562 263960205363288815) (.w4 336160959439903838 227511145786968394 64529996051581886 85218170598918058)))))) (.seq (.seq (.seq (.seq (.w4 292107621420172770 214982082098957286 81706201774071995 308149092344079766) (.w4 26819487438148394 40748977040588802 292105800472007578 344180075550415158)) (.seq (.w4 62559967805375002 84936695622207170 226664689334683098 214985745583641666) (.w4 108023330298206530 227362630262657786 318840794942871514 292140886190522698))) (.seq (.seq (.w4 107031789777257385 83388974109066083 106750313770617790 54543729087812410) (.w4 173149445252389094 99575030819914594 142223991733816026 94788873970981378)) (.seq (.w4 177263992780426226 38499105476649938 337708581937813734 165305094329803074) (.w4 216246382839794686 227367968905435798 260015802041047366 39908920171627034)))) (.seq (.seq (.seq (.w4 319826296919228430 53272208163932118 52708781714376166 182473070910047702) (.w4 95212181810517982 65661505247679067 24278395855642590 297168213832305618)) (.seq (.w4 71288346289963854 41447810969571546 234968446059482114 72834542924145182) (.w4 160093576816166446 165302723657144266 84937344425200274 52707832281368658))) (.seq (.seq (.w4 53130006074426858 107178527523412310 227649826134497234 107037420626712910) (.w4 18932420172258526 43418801800684646 11620573038183666 101544508468601730)) (.seq (.w4 257763237749131214 145565550312621970 128564617188541878 262971963508464738) (.seq (.w4 123503814171894074 129939630582339538 52994718915173534 306888480804375934) (.w4 129551750895048766 306920207981156306 74522654101014613 27658625284646294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26819590669274074 242571452974825474 306882016825508998 224550405856103046) (.w4 124070401968117994 72832270947259130 125193303980312110 218498719626105926)) (.seq (.w4 44553175447443510 214986243711632494 227367968905435446 18932420172257602) (.w4 305445295795405130 356407286891266 34835790473529666 90289603784805178))) (.seq (.seq (.w4 107601534354394094 100143358158242002 81700253107294178 335597171981093850) (.w4 101826164923369934 52707832263936810 53415269170611690 71990143288822)) (.seq (.w4 94795930652058134 179939860544823618 160374325950354422 52285568521278462) (.w4 319829281672988114 214557571826394214 341083863761623362 11611420782959838)))) (.seq (.seq (.seq (.w4 340099770852090983 246511719434788062 214985745509057382 291827120507689282) (.w4 326450450758959174 27099596682369886 65936576462127114 54397107575267586)) (.seq (.w4 224549941944190498 52707364216707298 20206135627023850 52565454205291458) (.w4 260723608244913638 216250115426427938 129695065269805462 228072030020637134))) (.seq (.seq (.w4 227509088646141906 341083863761623366 327848557117381854 318840794938540150) (.w4 299288277502099786 250023715259521774 71994455033378 299563259709556198)) (.seq (.w4 105905567825860950 239471435936107786 227086854787898538 227367968905432038) (.seq (.w4 260019070468954434 39909083092690486 179229546052255758 340233773638263207) (.w4 42714774997238210 43990191165213702 113083197118422154 179238440830703610)))))) (.seq (.seq (.seq (.seq (.w4 4153042289624306 318850621787013186 227367968905435446 344183936838474054) (.w4 327848333476170686 100138006691480091 280281201353494498 168674865801404262)) (.seq (.w4 100559527528171982 53833723834079990 53409994992059866 71990143288822) (.w4 228918666929576278 129693184132192614 52153459478041038 18932531569296850))) (.seq (.seq (.w4 107178514438235238 227649830429202770 260022918789928002 258605853197051446) (.w4 107743328560029782 33425890352104870 211512112252354 492600537317378)) (.seq (.w4 27374281176187646 27796098718958342 217657163825223994 214983108666791982) (.seq (.w4 109286802343270722 214559697652224782 71568232203067479 165587097554584262) (.w4 229474126340104178 57072309336480126 72833314784347722 176837575660212926))))) (.seq (.seq (.seq (.w4 260022940224390870 228919933830497746 72270609436968918 84936695622207274) (.w4 53834105832015322 226661687316121078 104782227819140162 11192772830367718)) (.seq (.w4 214554621112157738 344180457713508770 36951932650884070 39055763302588334) (.w4 227227227122112822 29910021292590167 43559620617641994 14567521898791690))) (.seq (.seq (.w4 215124189628531478 302521877884377078 52431657427212286 233838105326457842) (.w4 107178527594451102 39096385388876706 165580204202728241 245805683730617210)) (.seq (.w4 774058377937846 173748544740983546 29907169470251758 260017747706184234) (.seq (.w4 216111645604649002 53834410795014466 226661687316121078 149678689195332674) (.w4 7559 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2403,50059274766640745126874419882042113165087600541822),(289,174245509740037590659395304924432874881056),(216,792320313167218019869040836639),(506,1064705511587901903609458401422),(1816,42041622478407804660550162642531246234),(1776,320303797573167603004803173430553650927721738044309642),(1723,85737802158840825906577785397971271712),(82,729645818306961473),(437,48966845822184341235048481),(277,3772840181929306925752861690413084),(1889,3870538671180114350310866051642556659399001913150605561658964987637496717437858676752)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176837511212109585 72839558580115410 81703614961649194 54537235136191878) (.w4 90714109521892030 149676013287840246 10907475333025766 227089182620584866)) (.seq (.w4 341082785603718118 53272246811428870 53835037876487654 11614805109179894) (.w4 182473071018055634 294178415253329886 55663659061157930 44692567756736818))) (.seq (.seq (.w4 58618158283948994 63406381096960722 289710879352358714 227931305417840978) (.w4 216105679892452418 302939142557470314 171631894737393974 25444848852078750)) (.seq (.w4 24981937164328605 283518915301416834 94648054806813734 228070152932499626) (.w4 107037815805647166 66078456461727742 52989461859599866 82827265386677726)))) (.seq (.seq (.seq (.w4 149683795844596538 53271559616664334 214982082100397542 129833603836879266) (.w4 29104023606205662 5982711238688957 67486930742878218 104077161554058170)) (.seq (.w4 60589475218394898 224131303095994890 227790585212117162 64530344089689310) (.w4 52708257465304554 52848543987467734 182473070818433366 227089182430271454))) (.seq (.seq (.w4 105346577808821222 58940371086280730 72974185244205905 53130027566564154) (.w4 182473070818433366 171631065848289246 19917625431368098 29104023552857094)) (.seq (.w4 176837502388083857 321796269296911162 227508710690202006 179661834271000018) (.seq (.w4 316458746227136466 180329728482544674 340094603907769118 68194986155385330) (.w4 107178527594454238 53130027566564818 182473070818433366 316452810322024414)))))) (.seq (.seq (.seq (.seq (.w4 321801419005561890 341082785873203982 68233001022587210 26818070200654733) (.w4 25122648872386562 54116044742660938 54540829819870994 28081499075053366)) (.seq (.w4 217794529847092414 52431657428263318 53271048508999638 52567060445070822) (.w4 182473070818433366 149676198010755038 302939142446195490 168816840027609398))) (.seq (.seq (.w4 179661834373505978 68192709762688478 57104590434805302 64952015251906321) (.w4 53130027557521366 81312688116664686 65939655813305209 224548709285692930)) (.seq (.w4 224164687706134754 175430028987531933 224132045919165594 20339872198892726) (.w4 248472772494558122 13299866644054966 633342319984646 27514997189836814)))) (.seq (.seq (.seq (.w4 7389519175418634 180357571804332826 68192709762680406 55671497244477462) (.w4 341790647864725662 107037798625512482 217797905599372510 302518502048866722)) (.seq (.w4 179653003972777982 53130027566573022 228207441587537798 344180075461414506) (.w4 61579211887941930 38774305506232199 47358166979380254 227649821850928446))) (.seq (.seq (.w4 311769905516845386 38780838211160750 143210893477352314 149677087049720834) (.w4 53272246811432930 282812590645249510 179653003918644230 67772236973417950)) (.seq (.w4 53692994718079334 228207467358128590 182473070897335914 11620087919613918) (.seq (.w4 344071245594827062 343480077480827869 302941405992521702 214559805098105142) (.w4 52435213486957887 341083850717598706 273498624425141814 71414569707046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 226658663730717554 179652011672276586 6977009333770194 214976867998835094) (.w4 106335587664501058 47642579737182222 263540587093365762 227931305417840978)) (.seq (.w4 228775425394810078 302942681485744490 165584791238023478 44550541533353938) (.w4 38921700158934018 229897442485412010 227931314008034294 53130027585965050))) (.seq (.seq (.w4 228776722441641830 88314412523129394 129837297347003890 228916085542426922) (.w4 171632637878411682 169387804610601842 179653003824011766 214554655389853150)) (.seq (.w4 72974562126177846 263534024333789874 55664569382275670 335458302839821070) (.w4 53272246818641958 19916233740453350 52429883573477222 233843272172114930)))) (.seq (.seq (.seq (.w4 53834891975133062 53411511148152310 226664272794818902 302944429649368130) (.w4 107182100936589642 83669620384897063 215123798768159250 107178527594449542)) (.seq (.w4 7671110319252243 14575888654344978 282818620886680342 107036028905919494) (.w4 302521877884378334 179653003972777982 302944429662217694 53272246851148086))) (.seq (.seq (.w4 53692994718074342 228207467358128590 226668228538601066 233837216150787138) (.w4 290101786828932998 180363722139306838 324337202122400542 149677087049712718)) (.seq (.w4 179653003961244894 302944429662217694 53271108684814646 53692994718074342) (.seq (.w4 228207467358128590 214982082098957930 168816685526746838 11617390787500070) (.w4 284504137910885179 294219551371496374 70587785461966206 226664689335207402)))))) (.seq (.seq (.seq (.seq (.w4 284475955386192962 107041165756271342 226664689335207402 334156288775623746) (.w4 52435123485876974 104364936332935722 107737302566509594 5277957618895774)) (.seq (.w4 65239915550018454 73123435530230114 82688628305760866 10063286699763070) (.w4 30760450567897090 260015801988743722 302518502048866722 62559967711926270))) (.seq (.seq (.w4 52708781451314666 226661687316121046 67772236931470402 80575543058959262) (.w4 52434367484724750 168816496648066034 11617390787500070 55664569591171315)) (.seq (.w4 32721476811391607 180222014191633730 10062895868739866 80713162172735542) (.seq (.w4 180365328613318502 80572806965043678 245238266787992334 302523166271543610) (.w4 179653003972777982 302944429662217694 53271344908015926 53692994718074342))))) (.seq (.seq (.seq (.w4 228207467358128590 214982082098957930 168816685526746838 11617390787500070) (.w4 19493055125953339 143202376573457166 227089182620590878 341082785603718118)) (.seq (.w4 53272246811428870 53835037876487654 226661687316121078 233837216150787138) (.w4 176843292147648390 214554655471901498 286894371903481398 106751525976867666))) (.seq (.seq (.w4 102114688116921102 251008259144752998 107035427676423246 52431300945059038) (.w4 228916506596938738 53272246962823586 53692994718074342 335590170973243854)) (.seq (.w4 228207441587538286 214982082098957930 67772236788599782 245240470288143038) (.seq (.w4 84970613129160246 108157500925612873 71285043268752250 55664569351865270) (.w4 171634420079067138 154239738 0 0))))))))
def a23 : List (Nat × Nat) := [(339,1718903135059937592064517457390835709153344341772772145223807903285278),(437,5977398155159076872225),(2206,40378599329928257624151140554630778871813575417994),(577,7849918975935671147190909779812497),(481,5977398171653361967169),(275,7647018104644397702743524120985630),(1545,5977398155159076872237),(157,129968934380398167100596369),(1742,6899811946428109496385),(603,5977398155159076872222),(1176,299595254019319775439517220142479117629119199388528704155304787315038234392478762272294541196878208630816)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20338231521379085 143201195511579178 109151575184712894 217797905599237090) (.w4 52427985241448866 72270854514217970 129837297346741738 233837216120510762)) (.seq (.w4 7676831144544134 227508710690202006 245240470164669270 168850156188935734) (.w4 248472823817896697 250970580320584102 27945245833497430 179653003961240538))) (.seq (.seq (.w4 245240470142920158 260017661717716838 91838192684308982 53553309461186042) (.w4 214558263317562862 228916085542426922 344180457713508770 42720997303225318)) (.seq (.w4 42152202801316886 228910325846704142 168815070561110662 176839246138377046) (.w4 67772236933831482 215827894304446782 227089182581266474 214983108666788838)))) (.seq (.seq (.seq (.w4 11616325363898690 302983131717113810 50596430614955033 107741486067292470) (.w4 49048136799194118 43841271910572894 33854639512028386 36100447847515390)) (.seq (.w4 774071252878534 4433357584793606 20484715525374066 52433959439106370) (.w4 215827533482500502 228071660453173218 227790572224583634 344183936726669646))) (.seq (.seq (.w4 153625403307360587 62419286130892322 64389374509385202 269451827854386178) (.w4 160232901207720246 296893610908522806 161358066777790786 341082201488171322)) (.seq (.w4 214554655430218198 53834066114618934 276205543679796226 105905555055644986) (.seq (.w4 245946068989188118 64397131171431534 227367968805423418 227084827493865798) (.w4 227511210400353426 52433847810594782 104924700591722962 83151174788251978)))))) (.seq (.seq (.seq (.seq (.w4 270147810162313169 155171303678485022 105905554983426474 216251425213323286) (.w4 39900437534939798 145874726952304654 227367968805423418 227084827493865798)) (.seq (.w4 227511210400353426 52433847810594782 104924700591722962 83151174788251978) (.w4 307168246562884457 53553635924839250 72416178759337434 88034067139856382))) (.seq (.seq (.w4 145877299418701346 10907475467116010 158682761835514786 109151055617788218) (.w4 260015776159566822 160234533295429846 214983456553900342 344173882257245650)) (.seq (.w4 251821379281688530 79447658698704906 155167524335976450 160655045173773158) (.w4 160512705556058570 214561127998236126 107171951727549930 101543997326206518)))) (.seq (.seq (.seq (.w4 324620871961610438 337141465894556138 269445986718123694 107174794995892542) (.w4 223707153534883918 160234082277854166 104927676791855414 296896140688298454)) (.seq (.w4 214564804540438850 272826790626296138 257768949918274026 72129579902896330) (.w4 155167768945695734 239468068417634870 318840794938541298 227649443818178810))) (.seq (.seq (.w4 160655045059352910 160512705556058570 344180354773493214 79132121560056138) (.w4 271842698720250662 155167768920394038 499889114251830 10492968325812714)) (.seq (.w4 52431644491319546 160655045096180882 227511210477556178 344180354773489630) (.seq (.w4 331474438181159242 296893082547978654 44122377473169730 158682439526711298) (.w4 341082201488165114 104926345567080918 54118199657201994 72834143740691010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71715359497110 341500436909199402 104927676791850450 296896140688298454) (.w4 223707153531083074 269445119134732702 11192695610605878 341545203408634186)) (.seq (.w4 53836871812057157 234407441637114642 248474528970637314 19493055126114574) (.w4 113224909461198918 160516008272141482 214983456553903582 80858529844105698))) (.seq (.seq (.w4 10915378160015314 222164628811219274 44684982762051750 19915203078068886) (.w4 72833314779595543 264097223376834830 282253845658534734 96477521900019690)) (.seq (.w4 72411046273680882 94794981318789126 253263885750831434 342346708630831330) (.w4 269445986960871914 107174794995892542 228775597195205854 158688345121162706)))) (.seq (.seq (.seq (.w4 160234082277853434 104927676791855414 296896140688298454 214564804540438850) (.w4 271417169451254090 1901564600322046 7951696105774722 34133576360071438)) (.seq (.w4 19492750151975342 239465891052456898 1337077009548398 318848182245588994) (.w4 214842693155096106 258189852466813246 227511210309520294 341082201488168926))) (.seq (.seq (.w4 214554655407804830 101550482834171446 269444105497937918 103654012867775110) (.w4 299985188410822970 77676933227486 318848182395404302 10492968036008790)) (.seq (.w4 113225776988360754 296890630336218578 218920365184455114 341087806382479434) (.seq (.w4 214557571826784222 330215742192555990 501508336588730 297317060251288762) (.w4 334603380748131574 14428820324816854 292564996933493142 300967305775882477)))))) (.seq (.seq (.seq (.seq (.w4 246220774907380094 213294185740698058 18648956310332586 34693042863013894) (.w4 104225183523734498 16678567054351606 228065243767177550 227790559327885270)) (.seq (.w4 105626682931481594 214985745508404158 292523421479016770 297308985881559175) (.w4 214836830425652978 227508710770678078 1767583331419095 16678567048060150))) (.seq (.seq (.w4 292523421482024962 227368346944343034 302515671653881818 264481070158780382) (.w4 251710507647304518 50742386495136198 40604339803588010 492592227877242)) (.seq (.w4 34974328900355214 49617925644034346 334603380748125454 302377824577063930) (.seq (.w4 214701594965383482 227508710770672026 51161394922423567 109149604066690098) (.w4 302381436746277270 214701594965383482 53552527997705203 320149295635438126))))) (.seq (.seq (.seq (.w4 296050641916201309 124239967187439050 54679252323998937 305897261397416022) (.w4 104217954948550550 29628408934760774 53552394641541478 106753175518779950)) (.seq (.w4 40604339539352562 108016037345427462 298716386365998042 38493217284104450) (.w4 70727385416154 106890644273562582 4717937840293134 214842328158511506))) (.seq (.seq (.w4 341080595333323066 226665728765401178 103797125530195010 292812037985111070) (.w4 82127014149686958 54116723455335423 13863151877956266 214033074703371194)) (.seq (.w4 227509079952654417 261138961563025491 70461102948434 212727881285965762) (.seq (.w4 59432897574279114 54120558872697246 18793095479893762 138978594145114014) (.w4 64529970293840894 212761652573570614 0 0))))))))
def a24 : List (Nat × Nat) := [(197,16991383947741191232449843793318581442106529890315),(2423,6510157889),(2078,174245675893537058937290646177318097494050),(245,10425468058163223794308701888028706),(33,11693429366127456967182618271508488936870776127504),(323,2832368885889282676033973511272518679466885153),(1788,86402245994377441754826104769557937225624881330359625624735599390468369301537),(2274,329432215256704624592592164897744258957450),(429,560852471141849041178231556297469996441628),(775,104499885310342789248853874544167669691663790636016017746509963294),(1791,37820949148875406878716013948652449136038184771614),(20,9961570579069704200202),(1511,2513979125321929946304280959786798177190979472080529737695411251567540090871376831093106525195430939796447262)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 53270747857098653 228207458767275486 146018917366041010 227083268357427694) (.w4 104785754104728550 182473070941768634 97462618826971102 178954681051842022)) (.seq (.w4 226666738105651162 212766458753653046 256220764646218709 320109030232360418) (.w4 130536526619023702 219201908942508214 214982082098961694 100418101827438814))) (.seq (.seq (.w4 342106667422124382 321946498843877405 89871325347256662 54681155025832802) (.w4 182473070941772086 342099898316429278 295479978242935137 143908271796456290)) (.seq (.w4 212726962383031682 182473083793516006 175826725941483486 246225774513430550) (.w4 223987013495495094 298718615721418978 85224892435858446 38493144112236658)))) (.seq (.seq (.seq (.w4 52846929075045858 87334576092284406 180922024990017582 107178527478976694) (.w4 105630179034863578 214982082098961694 82544321538722819 102251242315256690)) (.seq (.w4 235812497236238498 107735662158220286 95633092665482842 53270782203331902) (.w4 298857677922697218 129412250307598678 87330482778736682 262271003574343990))) (.seq (.seq (.w4 135360840158222634 12736847940230737 175571315951338362 297457707790959586) (.w4 273391442647909390 38493719623174518 52846929075045858 228214957885818358)) (.seq (.w4 178670216586135586 214698309315137286 182473070941775326 135357447062624222) (.seq (.w4 135328108111138985 273351517760592182 108017197264471054 262273430213033986) (.w4 73295607793522986 102536277600569701 73260612350584050 341084233040202354)))))) (.seq (.seq (.seq (.seq (.w4 175578355570615539 84240223771233234 53270580382736590 228214957780697090) (.w4 130256700928231710 341084233268794326 214982082098961694 87330482778318067)) (.seq (.w4 135329250618183850 1759659050077186 214985745812628966 57492987449547074) (.w4 73255484244690410 166284007731561986 226663246298287910 103800458394540342))) (.seq (.seq (.w4 87330482778312487 136455150525026474 227083238242320918 84375188777372675) (.w4 123642825133726038 108161641181810742 109152339672629498 214982082099353898)) (.seq (.w4 250691983051400670 219200474494738562 53271108643260702 182473070910047718) (.w4 22034695413536734 7536849695080690 312234482643310594 107882223544113110)))) (.seq (.seq (.seq (.w4 302515284934462394 59435934128609246 279301364874944374 18793533566551554) (.w4 10625948933497514 272402955944792062 84514693640292814 8937339500037506)) (.seq (.w4 53270747857094130 52848556817580442 298865288604222934 162208946912172374) (.w4 109147387838664322 341084245943589174 262267533020698714 109183667324131626))) (.seq (.seq (.w4 40604339539352561 492591946861530 34974328893016410 53278212739107170) (.w4 38493217090641142 76497789222060506 174871713142865922 31315042647868374)) (.seq (.w4 105905533465068006 226666952737883406 227227231417211190 107881845556844862) (.seq (.w4 297273282788402654 38632460123833318 297168011968840458 158823125368898906) (.w4 227080459499542474 77059088838790138 331510411579951450 107455003166706686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214557584765951194 38492800633477078 84520865707261954 58196572834694898) (.w4 226664689334683098 341082764280271938 295167013760471034 93523349029200446)) (.seq (.w4 174164877624809574 54685110655721138 143906746939147126 178952310079820734) (.w4 103804306615114038 38498646161555866 57499267943038978 53130027591600618))) (.seq (.seq (.w4 228207441587537418 99191305650903338 27092531316466045 39759558083936270) (.w4 60313210078566402 56936244793379734 165163880099154426 73678319407403926)) (.seq (.w4 214842328046836022 262270999173470522 62559568164752318 54396815267792362) (.w4 226664689334683098 73573187265172546 195697206341342641 196541571325035382)))) (.seq (.seq (.seq (.w4 219204623283327894 255519000243702662 196126312452656134 197390342703356194) (.w4 200064419408057846 202879250782295622 205694103631500954 194998127533299426)) (.seq (.w4 18513355778758430 193443688677315974 193022678802437822 192605852070387134) (.w4 108022342595713394 265788611637085234 73541189626831806 214701169763620818))) (.seq (.seq (.w4 198798258773759722 231730715076532534 62559568107083638 64531056897886746) (.w4 85218325217609194 264381550235157986 70727384632210 103804306759557422)) (.seq (.w4 107178286894615458 228207441587538394 227790185635584298 227645552627747442) (.seq (.w4 305332229664577063 87333699915681598 103797125647636790 53130027551360610) (.w4 214982082098960726 23433498338952759 25826881842651378 493408038486622)))))) (.seq (.seq (.seq (.seq (.w4 36522591593627658 228496428614355914 320109287823051658 81136113649388438) (.w4 177401272959044090 227085390062096370 227227231417211218 219209047178811710)) (.seq (.w4 262273429913272502 58196572834694898 226664689334683098 6441920715756610) (.w4 252976110009131293 165157111208813774 227086854639129494 103804306726918102))) (.seq (.seq (.w4 227508710770672026 214842714695467542 140388455949963863 282539770059233526) (.w4 215261284980689762 73263687526850478 94084718313669142 191335641229494706)) (.seq (.w4 188805123979416882 186412505070245086 104221781808452778 96053686015166370) (.seq (.w4 57494332836349866 11752677677667474 76014528300506 298861693716596182) (.w4 214561231203539286 183597669401040854 182753214404957274 104789469104118042))))) (.seq (.seq (.seq (.w4 182473070941768634 103797228425120702 214985745508406474 52989568284465474) (.w4 54678990511086078 121670687648189042 221172912294399606 182469424481768650)) (.seq (.w4 17102802755983326 235916930480016414 28359555516137682 227368346862819286) (.w4 253862187635777942 177405030844407973 27098711990932374 34835824755677742))) (.seq (.seq (.w4 273383685951267114 52846929074259014 214701968628326702 182473070941775326) (.w4 38492872624674782 334610939854790918 28359555516137682 187251496946830922)) (.seq (.w4 214701968616006038 227509088657676250 17102897139751238 18338010433260574) (.seq (.w4 28359134608819594 282534749250063366 256215516263816206 321938626170914282) (.w4 87330482922652534 282570633753200686 0 0))))))))
def a25 : List (Nat × Nat) := [(1511,18819119668386156246573202413024112711260503785500),(1080,2810174321750583729207910430673956062479589406),(2425,18819119661576355030065641525942397043943674200092),(520,1477502316562377368236832689838766993737273311835443503138),(2157,2698669232634499179713775802361724346930110494),(2218,19084547253809643581295050990801633806665167850239484139683869),(775,1557169635748010713589994230002275265531111345007590907934),(121,1557169634012198713663172656760749893156741341111392649232),(45,3855452363670893340971761309815317250684075424275869670842075780286750844681256665113),(1803,52175971677215454280009261041752227869),(1618,12756333656045419979841429641754525725996146042291656816074782),(2007,9094662465553742945483175290091582863673235044568965136719381170608282180097563461696657672937516715164498681886)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 161500724031463261 214420102796480962 107178527328246090 262267507357459934) (.seq (.w4 105770783231514922 330768805021027206 320109987902720990 272684203080878222) (.w4 264383809598067754 11471773992814150 104785749592575998 179090702621936518))) (.seq (.w4 47217786054321630 262269259778293762 53130027552803170 52709159441597962) (.seq (.w4 52990265231214038 227083925550990814 214982081987680554 1767321368824183) (.w4 219199507923665146 302515676023294882 71882756004162 64536142233542958)))) (.seq (.seq (.w4 53553309460661738 227083925550990830 85258294303725866 144048081385759949) (.seq (.w4 108025284647656886 296191577129556386 85222096244908198 52988839096027806) (.w4 53130014614423018 228214958012957086 294639362926643634 179097406913188354))) (.seq (.w4 107178527413961190 262267507470965058 109183667324131626 105911683964281789) (.seq (.w4 118293279908504458 29634224326642746 330248198173821914 212345378637098) (.w4 34695087267446794 297317060251288542 16678567089872118 34551055542321502))))) (.seq (.seq (.seq (.w4 302375883182506498 214842328158511510 107882227850746170 182473070941768610) (.seq (.w4 293059864040511454 58483219150477514 64114771484941426 79870360963849574) (.w4 219201908830308638 60871383986019614 53130027563550506 88314412523128898))) (.seq (.w4 226664689335469554 297275030942716994 38632460123833318 297168011968840458) (.seq (.w4 158823206970787162 291541948532459586 146018917307449658 214420102746016918) (.w4 107882214965191058 109145149985072606 302524192943153555 292355910420994014)))) (.seq (.seq (.w4 112101032383684554 88321735501483298 62560882384766762 71994439172206) (.seq (.w4 298864953596773870 226665728879302998 53448289071076418 53835999934488789) (.w4 62846356134888314 265651499113061278 89861223487569966 121670919569607522))) (.seq (.w4 129412104246201762 341084233008617614 182473070941768610 53452004217790870) (.seq (.w4 228065857953399169 220333404118817102 262270999195230374 53271048504673762) (.w4 182473070910047718 118537763476805598 51583216549823770 39759201601653990)))))) (.seq (.seq (.seq (.seq (.w4 298721918560175118 223986223226490098 292665220008451830 89863362392563982) (.seq (.w4 111397293394037362 117308306568580398 100558904757919898 53270782171087942) (.w4 291539328528220162 214701968628326702 341084241760425946 182473070941771866))) (.seq (.w4 214985745508404158 1626071410514242 128707793941889566 104785990060016026) (.seq (.w4 214985745776577566 27099711457958210 286331483172306954 53272418643681538) (.w4 228214734442404878 110130694662458670 53413065854094598 104785749809764662)))) (.seq (.seq (.w4 214982082098961694 105808634710002622 84092463984351577 60027470371300034) (.seq (.w4 231023166356784650 52848552571640222 53130006108113154 102530131581931214) (.w4 161918808928098646 161499727619886522 227089165297062338 219209047179070438))) (.seq (.w4 226665728765401178 228103615199253570 298865017971867757 228069087908007218) (.seq (.w4 226665728879299614 171175302233265218 226666738151531330 60313943639431478) (.w4 256325111786966958 60455072886620970 20625002166423730 279154532839656370))))) (.seq (.seq (.seq (.w4 296190138314984294 227082602557153230 103800587273702374 62559568112058962) (.seq (.w4 58196572834695838 104217714346493450 262271003465292334 228207475948325426) (.w4 54436784353909034 54678354703097049 317575802618449906 14708319735716062))) (.seq (.w4 260860115368086526 69033514092790086 38493612245453470 53270747857879374) (.seq (.w4 53130006074425346 107882214966632750 104785753991226846 103799466298252574) (.w4 302557358606721430 235385195273062177 55382866745957042 126456608393858434)))) (.seq (.seq (.w4 218396061400370782 54679179304836861 295341976724378370 214982081987680554) (.seq (.w4 295379733818837894 172476921145794785 107178527363245254 53270893933305118) (.w4 182473070910047718 309238112471029726 227082602620061990 53271108796877798))) (.seq (.seq (.w4 182473070910047718 303507228136544222 148412275066085258 262271003468173230) (.w4 91832832551619230 226664689335731706 309242008125248578 214981094205622566)) (.seq (.w4 64528488547819722 53128404051231054 218361177751101846 341084245943589174) (.w4 182473070941768610 5187 0 0)))))))
def a26 : List (Nat × Nat) := [(528,154166228334569766565075581383623369426888361643679774),(2086,82212932807663280116219921),(1619,732911280834841296298152632345),(375,2821372335376863183321651654163815761632706633),(775,23203635748441992819181972934619383221749706661918),(2256,24910175897137060758717147704587395905022509092475469860028446),(2098,154166228323385363402766322095066623944546660408082460),(620,22016165668115785646340976771908273497527229685806),(1527,22016165668115785646340972842456538773433927057436),(1296,694302966923704478789749810789699112118628830367042977289340583018500)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 33 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed214040a07bf8f7e1ef4376c6eb8c7918962fec5cb8a8414ea299052e099c133424b8454888f10901fc439507140e261b3036586540ca61948328864d0b6615fc2a0053f0a7c14f029d853a0a7214e027403f6078e0ad80830014 else 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd) else (if page < 3 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d else 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d)) else (if page < 6 then (if page < 5 then 0x29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd else 0x2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd) else (if page < 7 then 0x2afa55f0abd957a2af255e0abb95762aea55d0ab995722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad95592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d else 0x2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be else 0x2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe) else (if page < 11 then 0x2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e else 0x2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e)) else (if page < 14 then (if page < 13 then 0x2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be else 0x2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe) else (if page < 15 then 0x2efc5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e else 0x2f7e5ef8bde97bc2f765ee8bdc97b82f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2ffe5ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c0 else 0x307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c009800) else (if page < 19 then 0x310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840 else 0x31826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881)) else (if page < 22 then (if page < 21 then 0x32026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c2 else 0x32826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c819902) else (if page < 23 then 0x33026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca19942 else 0x33846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc19982))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x34046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c3 else 0x34846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a03) else (if page < 27 then 0x35066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a43 else 0x35866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a84)) else (if page < 30 then (if page < 29 then 0x36066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac4 else 0x36866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b04) else (if page < 31 then 0x37066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b44 else (if page < 32 then 0x37866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b84 else 0x38067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc4)))))) else (if page < 50 then (if page < 41 then (if page < 37 then (if page < 35 then (if page < 34 then 0x38867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c04 else 0x39067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c44) else (if page < 36 then 0x39867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c84 else 0x3a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc4)) else (if page < 39 then (if page < 38 then 0x3a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d04 else 0x3b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d44) else (if page < 40 then 0x3b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d84 else 0x3c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b8ef69dec3bd677a8ef49de83bce7798ef29de43bc67788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc4))) else (if page < 45 then (if page < 43 then (if page < 42 then 0x3c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1c3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e04 else 0x3d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e503c9e7938f269e4c3c967928f249e483c8e7918f229e44) else (if page < 44 then 0x3d867b08f609ec03d7e7af8f5e9ebc3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e84 else 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec4)) else (if page < 47 then (if page < 46 then 0x3e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f04 else 0x3f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f44) else (if page < 48 then 0x3f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f84 else (if page < 49 then 0x40068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc4 else 0x40868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a004))))) else (if page < 58 then (if page < 54 then (if page < 52 then (if page < 51 then 0x4108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad035206840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a044 else 0x4188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d04520894110821d0432085) else (if page < 53 then 0x420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca8391071a0e241c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c5 else 0x428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426284c1097a12e425a84b1095a12a425284a1093a126424a8491091a1224242848108fa11e423a847108da11a4232846108ba116422a8451089a11242228441087a10e421a8431085a10a42128421083a106)) else (if page < 56 then (if page < 55 then 0x430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146 else 0x438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c7a18e431a86310c5a18a431286210c3a186) else (if page < 57 then 0x440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7 else 0x448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207))) else (if page < 62 then (if page < 60 then (if page < 59 then 0x450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247 else 0x458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287) else (if page < 61 then 0x46288c49188a30f461c8c35186230b46128c21183a306460a8c0d180a30045fe8bf917ea2fc45f68be517c22f745ec8bcd178a2ef45dc8bb517622eb45d48ba517422e745cc8b95171a2e245c28b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d1459e8b3916622cb45948b2516422c7 else 0x46d88d9d1b3236546c88d8d1b1236146be8d791ae235946ae8d591aaa35446a48d451a8234f469c8d351a6234a46928d211a3a346468a8d111a1a34246808cfd19ea33c46768cdd19b233546688ccd198a330465c8cad1952328464e8c99192a32446468c89190231f463c8c7118da31a46308c5d18b2315)) else (if page < 64 then (if page < 63 then 0x47828f011dfa3be47768ee91dc23b7476c8ed11d9a3b247628ec11d7a3ae47588ead1d523a947508e9d1d323a547488e891d0a3a0473e8e791cea39c47368e611cba39647288e4d1c9238f471c8e351c6238b47148e1d1c3238547088e0d1c0237e46fa8ded1bca37846ec8dd51b9a37246e08dbd1b7236d else 0x483e907920da418482e905920aa41448249045208240f481c9029204a407480c900d20123ff47fa8ff11fda3fa47f08fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f1a3e247c08f791eea3dc47b68f691eca3d847ae8f591eaa3d2479c8f311e5a3c947908f151e223c2) else (if page < 65 then 0x4fe2b5f56612b535a64b5bd68f2dca59b49ba955bac8b5a1cb4a542e2c544b1aaac149facb84d20ad894ab294a526ca1a56d9adcb519697814d2ae1e59369f6959fa7b35178b1f1424ab715156b4956932b184cf296fd6d82c5c4cc49d5d5bbadf85c0e96c542eab314e92b8596152448484a9091211a420 else (if page < 66 then 0x495a96056552e034aa294a52cfa6cd5a54977d5be2ba44d0c95916f7a5915658aef52e3ac554ce49b99305ac354e0e9c1169ea5954dfa98496742b755c0299b144b2b9a5812afdd420aa7856b2b055706ad2455e4b435344a5674ba0ad3527eab9e587a9c9d281a4e4565e997537626f14de095093c7a7de else 0x5338aa0d37c2cbe5ab89e4d301aadf59649a715cba4b95a6cb3e534a2e055188a9cd2502b8b4c72b5b95c425cf)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9356 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9356)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 24, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4248) : wantedMask i=outRhs i := by
  by_cases he0_33 : i<2112
  · by_cases he0_16 : i<1024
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
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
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
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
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
  · by_cases he33_50 : i<3200
    · by_cases he33_41 : i<2624
      · by_cases he33_37 : i<2368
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
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
      · by_cases he41_45 : i<2880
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
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
    · by_cases he50_58 : i<3712
      · by_cases he50_54 : i<3456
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
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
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
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
      · by_cases he58_62 : i<3968
        · by_cases he58_60 : i<3840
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
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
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
