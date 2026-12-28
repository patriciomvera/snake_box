import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 47).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3540d403480d0033c0ce03200c603140c402c80af02b00ab029c0a602880a1027c09a0254094024c0920244090023c08b022808902200860214083020007e01b40690190061017805d017005a0164057015405101340480114043010403c00ec02b00a0024006c01a00640180058014 else 0x650191063818d063018b0618184060818105f417b05b816d05b016b0590161057015a055c14f053414904f013604cc13204c413004bc12e04b412c049c1260490123048811e046c119044410d043010b04281090420107040810003fc0f403cc0eb03a00e7038c0dc03680d8035c0d6) else (if page < 3 then 0x90023b08e823908e023608d023208c423008bc220087421a08642180854211083820c082020508081ff07f01fb07e41f607d41f307c81ef07b01eb07a81e507841da072c1ca07241c8071c1c607141c207041c006f81bd06c41ad06b01aa06a01a606941a4068c1a106681980658195 else 0xd8035f0d783420cf833d0cd83350cd03270c983240c5c3160c503130c182df0b742d70b582d40b4c2d10b402cf0ad82b50ad02b30ab02ab0aa82a90aa02a70a882a00a7c29e0a7429b0a5c2960a542930a482860a0027109b426c09ac26709982650984260096c25a095c24f0924243)) else (if page < 6 then (if page < 5 then 0x112044410f843910d843410c843010bc42e10b442c10ac420107841d106c419105c416103440c102c40a10244080fec3d70f583cf0f383cd0f303c40f083c10f003ba0ed43ac0eac3aa0ea439e0e7439b0e683990e5838a0e243880e1c3860de43780ddc3760dd43730dc836a0d8c362 else 0x13a04e713984e4138c4dc136c4da13504cb13044c012fc4be12f44bc12ec4ba12e44b812d84b512cc4b212c04af12b84ac127049b12684961250493124048e1220485120c47e11f447c11ec47a11e447811d847511d047211b846b11a4465118c4591160454114844e113044b1128449) else (if page < 7 then 0x160858115fc57e15f457815dc57615b456c15ac56915a05661584560157855d1548550153854d1530541150053f14f853d14f053b14e853914e053714b052414685141444510143c50e143450c142c50a1424508141c506141450313fc4fd13f04f913dc4f613b84ed13b04eb13a84e9 else (if page < 8 then 0x194c652194464d193064b1928649192063318c863118c062f18b8629189c6251860610183460118005ff17f85fd17f05fb17e85f917e05f717cc5f217c05ed17a85e817945e4177c5d917605d117205c4170c5c216ec5b616d45b416cc5b216c45aa16a45a8164c591164058f1614584 else 0x1be86f51bcc6f21bc46f01bbc6ee1bb46e91ba06e71b986e41b806d71b586ce1b346cc1b2c6c01afc6be1af46ba1ae46b81adc6b61ac86b11ab06a81a9c6a41a7c69d1a686981a586951a506911a246861a106831a0867c19c867019a866919a06661994663198065d19686561954654)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1edc7b31eb47a81e587951e507911e4078f1e3878b1e247881e107831e087811e0077f1de07771dd07651d8c7611d7c75d1d707591d607501d3c7471d107431cf47381c907211c8071f1c7871d1c6c71a1c607161c547141c4c7121c4470f1c3870c1c2c70a1c247081c1c7051c0c6fe else 0x2120847211884520ac82a20a4827209882520908232088821208081f2070819205c816204480e1ff47fa1fe07f71fd07f21fc47f01fb87ed1fac7ea1f987e51f907e21f847e01f6c7d81f5c7d61f547d41f4c7d21f387cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef47bc1eec7b9) else (if page < 12 then 0x246c91a2464918245c9162454914244c912243490a2414904240890123f88fa23e08ed23b08eb23a88e923a08d923608d2233c8ce23348cc232c8be22f08bb22dc8b622b48ab22a88a922a088e22348872214884220c882220487521d087321c887121c086f2180854214c8522144850 else (if page < 13 then 0x26e49b626d49b226c09ae26ac9aa26949a0267c99e267499c266c99a26609962650993264098e260498025f897c25ec97325c897125c096f25b896c259c9662594964258495d257095a256495725549522544950253c94d250493e24f493c24e492f24b892d24b092b24a891e247491c else 0x298ca622984a602978a5c296ca5a2964a582920a472914a442908a3e28cca3228c4a3028bca2e28aca2928a0a122844a10283ca0e2834a0c281c9f727bc9ed27b09eb27a49e827949e4278c9e227849df27789dc276c9d927609d727589d527509d227409ce27309c9271c9c327049bc))) else (if page < 16 then (if page < 15 then 0x3088c0d2fdcbdd2f0cbad2e4cb712d3cb222c84b202c7cb1d2c6cb132c38b092c0cafd2bd8af12b7cacc2b0cabb2a9ca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca8229fca7e29f4a7c29eca7929e0a7729d8a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a672998a64 else 0x3c64f143be4ef83bd8ef43bc8eec3b9ced53a6ce993a5ce953a4ce8f39ece693838dcd3730dcb3728dc83718dc036ecdb636c4da63684d8f3594d64358cd623580d5e355cd523534d473508d3d34e0d1333d8cf533cccf133bcce93390cd93350cab328cc673194c63317cc5b311cc35) else (if page < 17 then 0x42cd0ae42a90a842990a242850a041610574159055414d051413d04e413504c4111043410903f4065018405d0164048ff63fd4ff43fccff13fbcfe93f40fcf3f34fcb3f24fc33ef8fa43e8cfa13e7cf9d3e58f903dc0f6f3db8f6d3dacf5b3d58f353cd0f333cc8f303cb8f283c8cf1e else (if page < 18 then 0x49d927449992634961253491924248e522248852194849211483d20848011fe47c11ee47851df474d1d1471d1c546e51b746a91a74681199462d17d45b916045491514525145450d13b44d513344a11264471119445110c43fd0f443a50e843890de43710d1433d0c843150c142f50b8 else 0x50214074ff93fc4fed3f94fc53f04fbd3ee4fb13eb4fa93e94fa13a84e9139d4e713974e513934e4538d4e293884e0937d4ded3724dc53704da93654d8d3614d713544d493504d193454d0933f4cd13284c8931d4c493054bfd2f44b8d2d24b052b44ac92a74a8d2a24a5d2954a1d285))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x523948d52314835209481520147f51f547851dd47651d547451c947151c146f519d466518d45e517545c516d45a51614575159455514d452514544e513144b5119445511144350f143b50e943950e143650c943150bd42e50a542650954235089421508141d506d41a503d40d5029409 else 0x543550c542d50a5425508541d50053fd4fe53f14f653d14f353c94f153c14ef53b94ed53b14eb53a94e953a14e753994e553914e353814df53794d953614d753594d553514d353394cd53314cb52f14bb52e14b452bd4ae52b54ac52a94a952a14a552914a252714995259491524148f) else (if page < 22 then 0x57115c356fd5bb56d15b256c15ae56b55ac56ad5aa569d5a556915a1568159f567959b566158d563158b56295885619585560157c55e557855d957455c956e55b1569559155f557555a556554a5525548550153a54cd52f54b5529548d5225485520547d51e547551c546d51a5461516 else (if page < 23 then 0x5b0d6c25aed6ba5ab16aa5a956a35a856a05a7d69e5a6d69a5a516915a316855a0d67c59e167759d967159a16645989660597565c59656585955650593d64d593163f58f163058ad626588561d5861611583160a582560458055fc57dd5f657d15f357c55f057b15e757915d257415c5 else 0x5f717db5f417cf5f397cc5f297c95f217bc5eed7b35ea97a45e8d7a25e7d79d5e6d7995e557905e3d78e5e3578c5e257875e157825e0577f5df977d5df17775dd97755dd176e5dad75e5d217415d0173e5ce97375ccd7315cb972c5c3d7065bfd6fb5be96e45b896df5b516ca5b256c6))) else (if page < 26 then (if page < 25 then 0x635d8d363498d063358cc63258c8631d8c162e18b262b18a962798996255891622588261dd86e6195863617d854614d852614184c6121846611584360e183460cd82c60ad82a60a581f606d8156051811604180e603580a6019805600d80260057f45fbd7ea5fa57e75f917e35f897e1 else 0x6599962658595f657195965419476515943650594064fd93c64ed93964e193664c993164c192e64a59266495924648d91c6469919646191764599156451912643d90c6425907641990564058ff63f58fb63dd8f663d18f363c98f063b98ed63b18eb63a98e863958e1637d8dd63718db) else (if page < 27 then 0x6b29ac96b21ac76b19ac46b0daba6aa5aa56a91aa36a85a9a6a51a916a41a8f6a15a76697da5b6969a526931a29689da2667b59ea67899df67659d467299c066fd9bd66e99b666b99ac66ad9a6667d990663d98e662598065f597b65e197665d597265c596f65b996d65b196a65a5968 else (if page < 28 then 0x6e99ba46e8db996e5db966e39b8c6e21b776dd9b716dadb696d99b656d81b5f6d71b5a6d55b526d41b4e6d01b386ccdb2e6cb1b2a6ca5b276c95b206c7db1c6c6db186c5db0d6c29b096c21b076c09b006bf5af76bd5af36bc9af16bbdaec6ba9ae96ba1ae76b95adf6b71adb6b41acc else 0x72b1caa72a5ca77299ca57291c8c7229c867215c7c71d9c6e71b5c65718dc627179c57714dc527145c50713dc4e7135c497115c447109c3f70f9c3d70e1c3570c1c2e70b1c297069c0a700dbfd6fc5bef6fb5be86f8dbde6f71bda6f4dbca6f21bc76f11bb96ec9baf6eb9bad6eadba8)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x75d1d7275b5d687599d657591d5c7565d58755dd567555d527541d4f7529d497521d447509d417501d3e74f1d2b7481d1f7429d097421d077419d057411d017401cfb73d9cf373c9cf073b9cec73adce57389ce17371cda7365cd87351cd37349cd17321cbd72edcb872ddcb672bdcad else 0x79e1e7679d5e7179bde69798de5e796de57794de517911e4178f9e3a78e5e3878d1e3378c5e3078a9e297879e1b7855e147845e107831e097819e0477fddf777d1dea77a5de57771dd37731dcb7721dc476eddb976cddae76b1dab76a9da976a1da77699da57689d9c766dd8a7611d77) else (if page < 32 then 0x7e19f827e01f7d7dedf7a7de5f787dddf767dc5f707dbdf6d7db1f6b7d9df5b7d2df4a7d25f417cf5f397cddf357cc5f307cbdf2e7cb5f2c7cadf277c7df177c55efd7bedef07bb1ee47b75ed47b49ed17b39ec67ae1eb27ab9ead7aa9ea57a4de927a45e907a35e8a7a21e867a0de7c else (if page < 33 then 0x809e0268096022807a01a80620178056014804200f803a00d803200a801e0068009ffe7ff5ffc7fe9ff87fddff67fd5ff17fc1fee7fb5fec7fa9fe87f9dfe67f95fe47f6dfda7f65fd87f55fd17f39fca7f1dfc47f05fbc7eddfb37eb1faa7ea5fa87e85f957e51f8e7e2df897e21f87 else 0x84721118436107841a10583de0f683d60f083b60ec83ae0e9838e0df836a0d683520c683060bb82ea0b882de0b582ce0b282c60b082be0ae82b60aa828e0a2828609f827609c8266098824a091822608881ce07181be06a818e051810a04180ea03880de03580be02e80b202b80aa028))) else (if page < 36 then (if page < 35 then 0x87b61ec87ae1ea87a61e8879e1e4878e1e287861df87761dc876e1d987621d787461d0873e1ce87321c8871e1c687161c4870e1c287061bf86fa1bc86e21b786da1b4869a19e8672195863618c861a17b85e6162858615b856614b852a148851e144850e142850213f84fa12d848611f else 0x8b262c88b1e2c58b0e2c28b062c08afe2bd8af22b88ade2b68ad22b38ac62ac8aae2aa8aa62a78a9a2a58a8e2a18a8229e8a7629b8a6a2918a16260890e239889221a8862215884e211883e20e883220a8826208881e203880a1ff87fa1fd87f21f887de1f687d61f387ca1f187be1ee) else (if page < 37 then 0x8c8231f8c7a31d8c7231a8c623178c5a3158c523128c4630e8c3630c8c2e30a8c263078c1a3058c123038c0a3018c022ff8bfa2fd8bf22fb8bea2f98be22f78bda2f58bd22f38bca2f18bc22ef8bba2ed8bae2ea8ba62e78b962e48b8e2e28b822df8b722db8b622d58b522cf8b2e2ca else (if page < 38 then 0x8e7e39e8e7239b8e6a3998e623968e563908e3e38e8e323878e1a3838e0a3808df637c8dea3778dce3728dba36b8d9e3668d963648d8635f8d7a35c8d6e3598d5e3568d523538d4a34e8d3634b8d2a3458d123428cfa33c8ce63388cca3318cc232c8caa3298c9e3268c963248c8e322 else 0x2444910e3de8f763dc8f6e3da8f663d88f5e3d68f4e3d18f423cf8f3a3cd8f323cb8f2a3c98f223c78f1a3c58f123c38f063bd8ef23bb8eea3b98ede3b68ed23b28ec23af8eba3ac8eae3a88e9e3a68e8e3a28e863a0))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2481 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 49, refAt (2432+i.val)<9285 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2481) : refAt i<9285 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4231, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2481) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4231, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 295904475608327873 71552015737470 229896433185259538 347837953076172202) (.w4 144330849258507966 270854641546236846 171212345227677254 75086574681262818)) (.seq (.w4 177405086693131926 349139878089532294 92819077369760449 226235519097051898) (.w4 186554556928689742 31460079426671794 133775017927059102 130961453567120302))) (.seq (.seq (.w4 179654528529271522 8942184362611634 136447239171122887 144049219532163542) (.w4 128001697023728230 211125786182026 319972089340036698 172057533441868030)) (.seq (.w4 349419922990766470 73543208279673537 6967255273508954 13300618436477778) (.w4 148267904196870146 14285806728712226 129418774217434822 219768629893467782)))) (.seq (.seq (.seq (.w4 101262914313068966 98026192625535782 102389651717162646 124204220357350386) (.w4 177269516076911510 175434624441324466 101688584325762586 171209081175083782)) (.seq (.w4 348997237827898986 133209997732815505 73450672555646 129129839134317350) (.w4 101689323004433326 195104385963985670 75619394328966 14294336330212022))) (.seq (.seq (.w4 61155895570405478 217235775838555742 60872333179947838 230744594779670158) (.w4 151086111131632510 77901651135893634 128428372095602282 128570183277024122)) (.seq (.w4 319969709969970406 126040817111205634 94507738222628410 171076482675968646) (.seq (.w4 348722957173592834 73542688623896157 107456338802052610 348540360724913150) (.w4 101264043925904166 58479718600870694 104641644850513550 348683327354112914)))))) (.seq (.seq (.seq (.seq (.w4 177545755531617978 99293401324000122 340665598260355974 329828927650335378) (.w4 49054580406396603 338827219172401138 50148372211762758 137858037092778790)) (.seq (.w4 74102275541899774 138276070674865906 31319354762925750 336997550152027702) (.w4 48907825589461622 33848489120564554 51722786084421634 131663758030737010))) (.seq (.seq (.w4 60590540538974074 100419288489076150 80151973212523514 104219303536690830) (.w4 348261114889047638 177544213530478738 212587788107583042 99293401323998790)) (.seq (.w4 138560298683401986 56059346757816190 215402975851775346 199074914710396914) (.w4 276487474014650378 102388324617752446 185743924688131058 212328187764613)))) (.seq (.seq (.seq (.w4 9647379427688830 130960491547661078 171489842925573279 212186453443698) (.w4 349391429906661650 130961900265739006 219762311890674194 178668107796909726)) (.seq (.w4 244533235121327586 69175565868406814 102388324573973570 77901651134714866) (.w4 175433198557793898 188240314325863902 126032347207502666 347732558995197794))) (.seq (.seq (.w4 345863728417276481 345726826476414294 23721617751215746 131663856811444266) (.w4 124208528007564258 121112071560040050 103937699703884914 108580774059379706)) (.seq (.w4 129129826086751254 138003718238311446 138560315874813622 177405013908066158) (.seq (.w4 101688584313836470 344316191852137222 82404705096771026 329828927650597502) (.w4 239189647325046459 173601064169448138 39624447036434070 11189753497978186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169945707657108974 57642621000424166 226098771539461566 230323808156717078) (.w4 139123605140345042 95211425663755962 128428367959756346 127025979407017118)) (.seq (.w4 319977187508031046 344457904324388519 11892388642989631 779324123847242) (.w4 261004894313979590 211635589452006 171071981487856138 124486613405635330))) (.seq (.seq (.w4 318422417881506494 11329863897782578 56789318160809998 348260212995463606) (.w4 212589390097220262 82967740949925402 108580756921060346 130115143118293086)) (.seq (.w4 57632969998799558 113227623807255998 104641425800370982 141232043418390178) (.w4 60591326455334818 124906876797388482 108862249056282106 129132063842702358)))) (.seq (.seq (.seq (.w4 83537481447708302 128428311859758802 226239787388871558 214956699099718) (.w4 212021367710095666 278737989691965442 312936494900249502 212589321324137994)) (.seq (.w4 82967740949925402 171069752229693534 57632969998799618 113227623807255998) (.w4 104641425800370982 141232043418390178 60591326455334818 124906876797388482))) (.seq (.seq (.w4 108862249056282106 129132063842702358 83537481447708302 128428311859758802) (.w4 42301331832021894 85922498071429798 96056271543141738 30470162397337886)) (.seq (.w4 211121382428282 56789318371968502 11189156503291390 173606836564465546) (.seq (.w4 278737989604546146 171216704563382918 31736374648574718 129130569136936858) (.w4 108580756905462778 125752280979278198 104219174679416430 64679241925594690)))))) (.seq (.seq (.seq (.seq (.w4 141231828484425150 68754577430881786 124906876761605818 59042466821770386) (.w4 177546090542468118 203157757841574730 61434463028717118 319972089450530562)) (.seq (.w4 60589586959634250 180921363492964034 77204294471718542 177545751149348562) (.w4 188380940110472350 344316191852137222 312200716730181074 57642165681718714))) (.seq (.seq (.w4 299843776725716870 59041908363304102 139966556759982754 346571547732283042) (.w4 113092461376642418 128428372095602282 128567572018566010 94507592163857638)) (.seq (.w4 346605894625858674 277436783028542753 236650157537165602 57636314711952862) (.seq (.w4 131804929219821858 61154431106879406 103936832221288374 69035060250478274) (.w4 180927935041179222 177545751394326158 188380940110466626 346605151483661062))))) (.seq (.seq (.seq (.w4 266067990848802737 139966556780168846 346292684131471278 177262828992669250) (.w4 188242878386738098 775805613214334 229057406996519350 32299977527068262)) (.seq (.w4 131804929321403634 61154430983671726 209494269257522466 60872135641335806) (.w4 104640429375030926 180927935041179222 77627301486728846 175433198557926318))) (.seq (.seq (.w4 101688584270187998 311357086103571206 68757286708676298 104640248952851086) (.w4 51722786059622799 141231038211366275 123788055118548886 58759720408255322)) (.seq (.w4 244531388259044166 129129839176261378 175433198557795246 63123793721497498) (.seq (.w4 236336514433748586 92820640750829998 127018080854804814 56085386036283983) (.w4 9843 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2482,2341843273915653119284651028960118277026666425462452371461),(2473,39881403849036278814434702772509605919),(2447,329432381815899344498772698376233800663179),(16,1544872250949815755269478129680539336595250831715110887428),(2474,22107821764915798693727489707060146412157854302213),(2277,329433212583317472236128608726920448245824),(1864,1025082362686254446030624120974),(2462,99565079132665809273915055971950140902790679555818695140315480093),(2302,990420041143532933364359241867),(1635,39549096959042677832212049052881379467),(1888,47136237887034734008643025521612140802382095671300),(718,99564828048605373455565780914061259994007117247814443164678463492),(659,55706729179655162387918035133850300235643976837942856190970487195472704654307002046201864),(2460,34896184058171657239844496439047438631970693169182)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92820284226348657 102816605902538346 126171602939088674 358382824654418) (.w4 279302223783067650 270855784051056306 107878276440724594 331369545271543894)) (.seq (.w4 179654528529271094 177263181041570738 124200895772697478 94788195334002635) (.w4 141091095246734750 136308193905417378 310118906042715098 211288816419310))) (.seq (.seq (.w4 21603846560743446 174308690260984418 124207372721396590 178813685668717074) (.w4 23714329121330134 139967746666333054 129411326866558626 324058179666384838)) (.seq (.w4 69175565868402774 82966607059291202 59041186785068846 101125368004414306) (.w4 177262828763417742 175434624441324466 128571961475141086 99293401324000486)))) (.seq (.seq (.seq (.w4 101159714821317510 78892268200641 31455552351311858 140389667001667506) (.w4 124204099913713686 244535356820104882 101264043925906426 64672168088505126)) (.seq (.w4 104219303536690830 101126085337091670 175433198557926318 188381051814219230) (.w4 346567991460301642 340665598525776790 131768560778421406 229052227267929082))) (.seq (.seq (.w4 31737663000741502 140389915979483958 230184685795479470 177262807313490946) (.w4 99293401346544506 230214797704365826 39908714000489965 279304160652886610)) (.seq (.w4 171212340876874674 315786227293160318 229620202354573449 56512047976480930) (.seq (.w4 17521819447918602 23719452976939502 303501194870956771 215403031686357294) (.w4 14569587904417362 48907825760112130 186270375997276478 234543290541380790)))))) (.seq (.seq (.seq (.seq (.w4 56512073857304654 186557129550397442 315749805904434354 141236776271679110) (.w4 60595608539042778 217229037110100862 129411326866558858 331373879037726370)) (.seq (.w4 110410670685496314 64671407839185914 230181644826248846 177262828763417742) (.w4 212587788107584434 188240314246176274 230213272962534218 3870450584322193))) (.seq (.seq (.w4 31455552575700998 72835934584114850 130960023322955266 324055529549276850) (.w4 100419288274898290 59041350003002250 180921221801511958 169101278646310542)) (.seq (.w4 177545751394323258 270853108286694558 101688584270188058 344316191852137222) (.w4 320574596213581266 109284830905567241 213434601044641698 95071384063515430)))) (.seq (.seq (.seq (.w4 177405013714339862 188240267046622134 63123793721496810 71145804760651699) (.w4 203160085685406754 105207545573084302 320533832422591118 177545755531614130)) (.seq (.w4 188382872845755550 63130528227986250 213474209381819962 53555873543560901) (.w4 71633773987046 261003292291302338 130962720604497082 31737882078288206))) (.seq (.seq (.w4 83249529434055575 305367091936172838 41167448578923777 41206120510586886) (.w4 129271998112667605 226380246536495574 228631848872613847 206956780996856518)) (.seq (.w4 214699005185952538 82264921259315282 98166938671057918 59323293100084002) (.seq (.w4 64952328763147934 128427027817236266 83529922159906330 51727935479156362) (.w4 101685736910164178 146972053429097390 151225410081196614 107319900521957214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72834641769072638 130965997687869350 42297908513446170 147008559500427942) (.w4 118718868354310606 137291445022689690 16255719134790046 129267389497278786)) (.seq (.w4 231585171376637526 41171013404132582 227928358988090946 177263490326398566) (.w4 66398105052062598 72271356763244989 137297221759994318 32587881960112542))) (.seq (.seq (.w4 44127149191660578 11612477024436238 314901339547828542 130118737976038170) (.w4 51730808916091366 148833731699868550 347136507720828518 83529574164011290)) (.seq (.w4 124909874755210818 128567572072830874 139124567243822314 346852163681978390) (.w4 99292224458787470 347173964173740874 198934632484637209 230321441693703430)))) (.seq (.seq (.seq (.w4 72834861035229206 348120690905124774 319972089607816962 337111978011600030) (.w4 80157604174561558 2744743968703182 172479051167630990 261004894243853098)) (.seq (.w4 173319786888633646 128428376500407914 184301361136864790 45529593367168614) (.w4 336538604020371122 40745077173587562 133771066553864982 128567614935338710))) (.seq (.seq (.w4 115478237008073962 213998964041124934 316313954093044798 322088374414541098) (.w4 72127538333182 177268081695985722 175151723581215666 188240314325865338)) (.seq (.w4 189645674764244202 6093428084642934 309981540370808854 129836820672218726) (.seq (.w4 184160627934043438 284505025952846054 300651231690953818 49051397843913058) (.w4 151648648812239206 25264623511079906 38352419423979102 199354654423843050)))))) (.seq (.seq (.seq (.seq (.w4 146156592505103822 211180593570324854 107878456751232950 108865715075222242) (.w4 203160085866154898 213995313313023230 128428376390575110 101688584270192146)) (.seq (.w4 175998012478392018 14290479499252830 127862810778730574 298436874215166862) (.w4 319972033568905114 301956740715487098 40749702785082274 177265397201568002))) (.seq (.seq (.w4 14288778683813442 127862810778730574 298436874215166862 319972033568905114) (.w4 15411220104454010 147282565419568646 90709836253563242 128142490331841270)) (.seq (.w4 24848694352740362 53409879029122570 103941152885120574 172479051221895710) (.seq (.w4 180926062233588522 129835622301111950 175433198557930530 126036169755662234) (.w4 176138337709788646 152213218087472690 146297330103943574 48203127720874926))))) (.seq (.seq (.seq (.w4 143764974499464718 273953133991890566 174167952641428546 243970237965210458) (.w4 179655366096391006 129131891905468046 146301255584252346 177405013585762242)) (.seq (.w4 212587788107583042 126877876027072378 189645674969761490 91835113293685026) (.w4 122336146720232566 225679750299323398 130959417748562942 90958133506675578))) (.seq (.seq (.w4 299849007979105674 127865362150787714 98448331137321522 179655284484152938) (.w4 129838457041919590 212589329957065650 61435785755430470 204564200747736679)) (.seq (.w4 261985280675742354 129129967998142094 45536933531030550 132367690288006066) (.seq (.w4 124909874757440430 62561685662406554 255230237717631886 15591322014126986) (.w4 26002494367014801 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2277,517252295632428766509759761344733642989572),(292,1557181601335278021885444111101941312005967972777632972805),(2446,4868335430790561378715173678284864),(2141,6957661333365895882983030169786710864652206121315449749426506805209604100),(19,57450689546023352217357590526276309217453424467492006361531313442192372244484),(1520,42041744266957635338446042045521084555),(1813,347128227970284456400256973296362870489227),(1945,6681699358777973060234959367375196896501655676328839929495741596566790148),(110,3673303066877851121418183791222448227248622823956785217667312424159870324389640798212),(184,10648579513145402487342083772530719)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233422944904216961 127160313222332710 80153369275341746 111117729677641358) (.w4 175434693162114446 126877876027070362 184301361165305554 344914158389231930)) (.seq (.w4 284366492576056841 321837075927733310 309975028950703381 130825316030422318) (.w4 108862249078429622 344883415168519766 175433198557922918 188381051814219230))) (.seq (.seq (.w4 184161534174631182 201300318621602934 223281668352836906 352417149419682) (.w4 17381614535376902 130819882939777514 110416920000924002 174308694512175334)) (.seq (.w4 102393968159298398 111122179335721750 177405013704121742 212587788107583042) (.w4 126877876027067974 189649548848858834 152213218087472690 10354836744274582)))) (.seq (.seq (.seq (.w4 13300944637993294 53974491084161038 84798860708118934 294497104981985810) (.w4 330105351936346986 321797910071674478 262833777277079174 44123983691189130)) (.seq (.w4 108870379409707838 249463398063607382 15562017416876122 177545751101505850) (.w4 128570183324077634 189506848538563818 213994153629520782 184301361129921622))) (.seq (.seq (.w4 5429024434000102 340521265825644838 23293070124974486 15555952928296662) (.w4 212589385813786702 125194648221060678 176000018310825714 329828700249727266)) (.seq (.w4 98448330902184838 179655284484152938 129838457041920402 128570183324079026) (.seq (.w4 80609271326905574 132512289112135109 74102254143216302 132084553234449422) (.w4 42715281612543670 23153762915124246 300405970633297438 180921982014661026)))))) (.seq (.seq (.seq (.seq (.w4 33286174860187278 177545751194832602 128570183324077634 61435785674822890) (.w4 91836586361687526 169101463353235394 279258837096141566 41453678030693666)) (.seq (.w4 51446619534304547 57639305384891206 56507366474586010 196118564327817511) (.w4 52991463308596294 304486339912601818 107878053009756250 108864439469935134))) (.seq (.seq (.w4 203160085741773446 173601072759379834 11330847469014634 782579573261826) (.w4 9082093007470598 128142490322534574 23302407553620266 71126815543358)) (.seq (.w4 177259341190733762 212589329957065654 99293401323998790 127865383498878438) (.w4 176000018310826546 170227182792020678 33294767955481346 177263327048568534)))) (.seq (.seq (.seq (.w4 74102317396889154 127157027325810358 129129968002991758 57634460539491350) (.w4 132367690288006066 175433198557926318 101688584270190490 176134875906248214)) (.seq (.w4 23191872300845618 180920826674613273 279296133479860754 128142490325815414) (.w4 147282492696893738 286048947239325758 15552473884852630 170086475369612018))) (.seq (.seq (.w4 255227519041737438 177262768646854594 329828068688466870 188381051880282010) (.w4 344323372797726182 2789961527399306 132367660399922905 212589329957065646)) (.seq (.w4 236800355778530954 301956724418348478 175434624441324462 57632437542655898) (.seq (.w4 203158505354074699 128430184527627702 176134875909395322 284086614473674378) (.w4 145593642551681414 177266092895568186 212589330000580162 14289500133461574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294353666223020619 13164270226571266 302523939476940238 23292327083705222) (.w4 14292081486794898 128428367757509050 125189842155018138 152213192316880626)) (.seq (.w4 58479542577699403 104363734688801938 284119549299463090 10348670294364305) (.w4 170086479771533314 236791260254507742 212587895483466170 236827917759483462))) (.seq (.seq (.w4 23293443758037285 133634890208838562 26533567208952030 128570183325784650) (.w4 236827917759483390 240312398894272209 14145232223276698 107876420887973378)) (.seq (.w4 72170483424986 102391837962601998 179658849399545406 129131891905463754) (.w4 31737302212355502 240350070169998426 183458649769975857 8943318222049510)))) (.seq (.seq (.seq (.w4 132786788901651362 100283563077442223 107034147746417682 269589584699788802) (.w4 169944436512063806 57921475031175938 94931179068133074 262162757218799290)) (.seq (.w4 302799530255911117 123505145425497782 775857975789798 11893230550059870) (.w4 39619194446615538 302941384610618822 171216004364436318 32722434781549310))) (.seq (.seq (.w4 177262906123944190 212589329957065650 99296047023722054 189504937300002514) (.w4 123923359422944526 126880216873507402 41306810670484298 172334684441347602)) (.seq (.w4 52011399132812070 212593908434011366 336969629601563030 37226532537304686) (.seq (.w4 122657159950830830 45813963057595918 46100008063012278 102386525153199758) (.w4 203160047220362858 129131891905463754 177405013718802526 128570183324077634)))))) (.seq (.seq (.seq (.seq (.w4 183311014644094182 145492023766094962 8094074213695733 73539329965098478) (.w4 107878456757393334 172479051327276686 262830440028246826 173319563571041302)) (.seq (.w4 177545751374663274 270855784051314242 14287958357380678 152213218087474266) (.w4 6266067410125975 146440318152418458 74100978459413742 201328720293595490))) (.seq (.seq (.w4 33011202618884406 11752763749109306 49336970086908406 492600554095658) (.w4 272399073062486018 110135187215681006 110411624188945274 174167952641428194)) (.seq (.w4 243970237965210458 179655366096391006 171911119088326286 177405013621673558) (.seq (.w4 212587788107583042 101688579975224850 125187870763453190 284083995573425418) (.w4 123923359556899722 184160602173538710 41342348163224694 39619194257481277))))) (.seq (.seq (.seq (.w4 41307451683710414 212587895453844118 189649548848860742 284085846643117710) (.w4 14287958300103562 340664198044787106 344322917770929310 122656275324375079)) (.seq (.w4 136735457275610026 123500412422920894 108580774059379706 203160085718436886) (.w4 177545755669630570 128570183324077634 123923359353607402 294533788402520294))) (.seq (.seq (.w4 209636750318179929 18790106115676362 17521819447918602 130823030962455022) (.w4 110418311440566330 59044700139096294 129833723979832086 129131892057773042)) (.seq (.w4 145597400638759090 145453162760307002 152213192317670518 175433198557795246) (.seq (.w4 128571961475141086 125187870737765606 236796199486035210 101686707413655434) (.w4 298442496271655330 135505466 0 0))))))))
def a2 : List (Nat × Nat) := [(572,470633787003531493082685698676536393739046033241790930154826485000953426390138886),(2376,384643665781666362773427867269785861713873334794592268),(73,25812999455403301632736633558296361788287057437241271507845126),(188,1557204057034428151667913388384315476124457898684136529925),(19,181107823905496553513875931663920869002027376692428829),(110,856063883214600669128487771679285315946773718675958558030023251697680),(2018,5132048860712601970014154822729867),(1682,7013023626222700137467616994922502900297666380479325330770797139687890973),(1707,17500108657011910979076122371988455015711531276978329848405902941189933661683733218925376235116806148),(2060,14246067277633649442276968390416597492593720216619094337867055779870359557),(2152,54736066947960306314651817497459631051336440144353274459153951962755322060816),(2071,56997548198023662576571356508598608998839849983801415735654096459677527293956),(1033,815637128254786040626291995818436268971412332736077963597339089412100)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319976745167168977 73538891975397415 107879053757844894 108863760865101438) (.w4 129836786364649050 147422525754769730 128142490322534658 23302407553620266)) (.seq (.w4 123923359456890922 14293584589165254 5288125001138491 126030693763716814) (.w4 116467621568151958 123500116115916842 108580774059379426 203160085718436886))) (.seq (.seq (.w4 147425205814365802 128142490453737730 339251621983230250 205410807408558742) (.w4 145460923736326522 177405013865333142 212589329957065654 62561634122796614)) (.seq (.w4 123923359435527434 176000898582387274 298442496363793942 329828068886128186) (.w4 245801577639223715 130534769945022578 74105402366132947 127301548863987394)))) (.seq (.seq (.seq (.w4 148129103563623971 29910601096299218 171211705224200502 10947556119483230) (.w4 79308154020499441 130819440363900470 123506897857617274 24983350269774630)) (.seq (.w4 102386529275937634 203160046979189846 50736266397287722 129126845292413418) (.w4 75963109939494 174032296166499758 14290080058250046 8937541609391010))) (.seq (.seq (.w4 302941994338815702 2751607427501506 175439344655995822 101688579975223194) (.w4 126883498081323782 189504937300002514 176000898743866638 319977076064854306)) (.seq (.w4 41596447173804111 278871339656479790 184160627958290190 45529593296393310) (.seq (.w4 281550604886254447 199363162770972870 57637600142890102 262798160068805554) (.w4 129126948619887042 207659734068035590 171216365423233266 45534661445882622)))))) (.seq (.seq (.seq (.seq (.w4 255231693646136242 124909874711694898 139404354248710042 255268029144440714) (.w4 129831679497150289 40744583327323710 22596877358923798 274654828661768826)) (.seq (.w4 32727953707045094 274685971340396134 129839371886728845 169101312951132562) (.w4 139542978535825022 128570183324077634 296222638255834018 22026836441768897))) (.seq (.seq (.w4 361045709226606 339396976796303362 23300320185355742 184301361136862114) (.w4 78680607133926 52011618267894562 129835622302156006 152208592434168646)) (.seq (.w4 352528961274695 32731823621079874 35510148751103090 207799591085473814) (.seq (.w4 45248448995598478 29485425359130218 152208304671362526 102818796334121799) (.w4 198370909423078994 21888530145411134 49335836212527270 70383797208106))))) (.seq (.seq (.seq (.w4 139406647895197198 183314596653367958 243973755552470110 46519792630076534) (.w4 5700536147838458 352520180532738 17381614535376902 84517068882248170)) (.seq (.w4 129268888559618254 80153291804319098 174449436295631698 111115371872454286) (.w4 52149439388257898 184296640917213974 128428372072272990 128570183277024122))) (.seq (.seq (.w4 126877875946460390 123923359289378514 131664135888511202 179617726138355578) (.w4 100136533490207586 218639049026374726 188240309998128214 108864074439494727)) (.seq (.w4 110555497056901046 138386190430966710 97324180144589450 46657301399806386) (.seq (.w4 57920453682466650 102818487096515782 106892568459021914 107736349129247714) (.w4 102389638950488798 269447404239521414 177545755470007630 139403585505136194))))))) (.seq (.seq (.seq (.seq (.seq (.w4 53976608800969646 186688945140502150 198370913788302514 22310742355943410) (.w4 70375453041018 128428376485601078 212587788107584370 99296046968151570)) (.seq (.w4 296183042880900630 49333714655580026 138134555875544930 283524339848384158) (.w4 194262121641615650 22306898379740734 44122789606924430 46693624030889222))) (.seq (.seq (.w4 22029623862693725 97320868777101962 185846840534701402 269450358974256298) (.w4 128428372033998158 138134843518031078 119877062094820270 182331105022378605)) (.seq (.w4 126179939453832526 286049355272359770 301530070948971386 46663001014212102) (.w4 175434624441324470 188381051814219230 296183042880899846 49333714655580026)))) (.seq (.seq (.seq (.w4 138134555875544930 283524339848384158 228598920589287714 138277719912416878) (.w4 287741739938941918 319552570013453826 100416724125294530 59039378587192314)) (.seq (.w4 173603082858340766 52152218253988850 171213208500899414 32730504916698490) (.w4 131660631411199842 284078704126922582 189508815702791054 177405013699790578))) (.seq (.seq (.w4 212589330144628290 101688579975225210 61442421582531334 109106822971074002) (.w4 282813965145933470 188382546333472402 105068838566202186 320254354792845018)) (.seq (.w4 282815013044163502 105067867895206778 132786295175974338 128428372052483686) (.seq (.w4 132366711087369798 183175250769157990 119563124821168358 122373361564853690) (.w4 100840229416930334 225679093340113710 225713495926969270 45537745128594753)))))) (.seq (.seq (.seq (.seq (.w4 127160158406902706 123505506384814410 102388324591929026 203160047087586390) (.w4 212587895483605902 99293401323867718 282816022323990038 214031760409170810)) (.seq (.w4 279297507796917785 289997899075489366 8937799141100458 273811314216731066) (.w4 177267497443593942 128570183324077634 225675592771900650 51026016691523070))) (.seq (.seq (.w4 344743600967582082 127158899974017086 123505506384814410 102388324591929026) (.w4 203160047087586390 175434693206287246 126877876027070362 184301361136862930)) (.seq (.w4 312509321667581891 57633580180513422 311280059192643646 105069432202272309) (.seq (.w4 145593900508581518 175433198557665218 225675592771898950 152213183569530366) (.w4 90567161612507075 181347166615045034 344740427176545906 299843798186007754))))) (.seq (.seq (.seq (.w4 74388123047237566 60871744799313334 102106849595033830 179655366096391006) (.w4 320250957404378766 177405013702281370 212587788107584438 126033451016328422)) (.seq (.w4 183456906028322326 183175925054613063 71577976472491 285353738369434922) (.w4 274654497936840998 8937799307428770 14288679853823898 184160602173412442))) (.seq (.seq (.w4 299955481198924006 13300944688975350 289434983481806354 107878551215476526) (.w4 108865715075221186 173319597910072622 129129826292403818 33006722835881526)) (.seq (.w4 23302575110952482 128428376390571970 270855784004260730 99293401323998790) (.seq (.w4 14288701421455058 184301361136604250 123506295585214694 102395737685823710) (.w4 321097322 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1459,3189218923515477282454234318141517791597019141),(2267,1544850549294534611801153736619929286260836186150098026503),(1416,1416267480233946034555067026340613285918883847),(1951,1066738131932677161621510065309973126921411547616698810372),(2104,104501693127916015235246434165666130964469210363923619417319243790),(209,3824951779316231341091045542379992372955671887843548166855412827964771653685612756996),(785,1532676648507218205700060554644465027528336888416693174378),(331,93546519248481528973747568421513422288240133873418245),(19,2698716877482496140502663526726959856995598400),(2009,329430719915816285100528922756086569746448),(1603,344405969034916948692549913380466359238795),(1945,6681699354663307752013103051281595131777183483031878357636312292183482384),(234,190083635776215362583629803081210294553421227946491911),(2027,849309907599568856297051079383004772168871538772944807701328313851908),(1520,54736066947960306314578256962204380775755876573077551491224237367842018828292),(2449,31922293116420269710554155096862030794064647982707905904051987608422238611583712896828829012976705553)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 320254354858906609 175434624441324466 125332478018918298 272091271124160570) (.w4 294357093432626090 32726755307102598 344741028252557718 183176371728351894)) (.seq (.w4 128428367777305690 128570183324078962 126037307894729546 11159977536982506) (.w4 146306826329456642 123503672513859062 233276349111273154 175434689044485774))) (.seq (.seq (.w4 146268554768616198 215121418342334758 59042668557174826 279297507916975126) (.w4 272119874464588542 8380406875360170 11188976069181446 177265985627431646)) (.seq (.w4 212589329957065654 101688584270192146 169945677605571334 233314101978272482) (.w4 213573006319097889 59041234035214010 44127402553183254 78892227691782)))) (.seq (.seq (.seq (.w4 226666454634397954 177547460490231898 212587788107583042 61434943941971526) (.w4 149083304721711510 233276847593562518 177267222641709826 126037307921995674)) (.seq (.w4 177267497442909799 139544426150795203 177262768859584034 101689323001156474) (.w4 129134949028825862 296190425970312006 128427603348623202 99293401268294522))) (.seq (.seq (.w4 125330987602742806 177263082096886422 139542978568428007 102388324632305994) (.w4 177409377459180530 126037307932087526 175435809735644078 107738269026395023)) (.seq (.w4 126181760537007126 46663718012002242 105068839496780690 138557056141561282) (.seq (.w4 169101312951133070 213992061864319462 225680918566473558 128428376390565966) (.w4 212587788107588766 99293401323998790 126040185747611938 179616304659767162)))))) (.seq (.seq (.seq (.seq (.w4 58761021778761654 325605329849617842 319126337327536814 128428372052476822) (.w4 188240314325865338 175998012478393162 177260775819772554 115478177130975462)) (.seq (.w4 324195992323034514 99293401311939130 296434866535598998 325878197828912646) (.w4 213995403375215522 273808861763931594 152213188022047862 212589330000581558))) (.seq (.seq (.w4 125189099181379142 132364305893889290 47331337557182194 132752082395010222) (.w4 172055541665178662 36522823656477518 302234896602042074 633342351967386)) (.seq (.w4 20900172023398402 128428367677037950 128570183277024122 22871751087295306) (.seq (.w4 302762946839253702 289005070182449154 213995403376402010 273810008466460374) (.w4 131663955601457802 62561634145342382 11339775847142270 70538430316550))))) (.seq (.seq (.seq (.w4 184155066079191662 102251267031400854 123366340710043222 145321393412968042) (.w4 23300762503419426 177405013872414714 212587788107583042 130960878097075782)) (.seq (.w4 103800415442214831 119982473416477530 199358911018639690 175434693206281778) (.w4 125191740608810462 172341366629700490 245663881006089670 211108399612870))) (.seq (.seq (.w4 32722009632086258 23301986563720066 130964941089476434 175434624441324462) (.w4 189506848563599258 325495271372559474 33993349946217221 70375477281366)) (.seq (.w4 145593097065005950 213992074748174958 128428367771668474 14289500194936730) (.seq (.w4 128003522439578927 21044019253806726 94655111458527002 151926120827266086) (.w4 310124248973508766 127866538803789882 175434624441324462 14287958301677466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2049409412727446 233308007395430542 288585344572001061 188241804670735346) (.w4 56647003643808586 325882059064547098 320252095706633022 289011551343152586)) (.seq (.w4 177259302566167190 128570183324079030 183313608776946922 207765142181712990) (.w4 200346332328824454 352924001968018 129971755543627406 211182930187586582))) (.seq (.seq (.w4 329397090092127254 320252383268119554 139401193130235842 325456865732005714) (.w4 177263511762179190 175434624441324470 188381051814219230 189649548848859910)) (.seq (.w4 325495984329528202 145603344972719141 128428367769573310 169945677712003962) (.seq (.w4 145282799790789346 129837593784427558 9077574701482582 299144693568307358) (.w4 13305961353511574 177259302789120002 124909874755210818 205446709149636506))))) (.seq (.seq (.seq (.w4 175433198673006461 213891207567972250 102248953027433457 299844880515532422) (.w4 188241744517211174 22173423930084691 32729723136704514 23298580637355874)) (.seq (.w4 177265135216955218 270608230682662810 320252598016484005 177263327041099714) (.w4 99294221685298042 213995012528577139 277148109738547098 320254436262483054))) (.seq (.seq (.w4 21041064249331718 302522393082920966 37507805736403606 177259302789120002) (.w4 128570183324077634 270573046350154502 74219442575987 20339859179244514)) (.seq (.w4 211179923555419790 329397090092127254 320252383268119554 23295239156733890) (.seq (.w4 238202414680313722 325460628153245194 189649136578928230 177262687015212298) (.w4 212589329957065654 99293401323998790 104646097733389822 269445003263808498)))))) (.seq (.seq (.seq (.seq (.w4 58759686048516954 177545755426621222 273845716956417602 60590664972830405) (.w4 104641992706034558 99294109938420626 51590559919737002 104085171766756486)) (.seq (.w4 129840935270811238 124909874711696302 99296042673182618 325494622802613362) (.w4 100419619190806385 203160085722760846 238239132346815414 325459906740031529))) (.seq (.seq (.w4 73677941539153554 143908121301549974 212589329957065646 325494622837476102) (.w4 347414370753253409 273812052887277162 177262901773928138 128570183324077634)) (.seq (.w4 321976185544444746 360156679181949 279302223783067650 175433198557798066) (.seq (.w4 152213218087475098 21752898220166794 202029779239247402 54121061182669854) (.w4 70375186956666 16959393496498674 39625048460301138 104079760136540950))))) (.seq (.seq (.seq (.w4 238204691005384338 177261115055873638 101688580107735930 319127879276235526) (.w4 130966057682403978 212587899755107414 306004667854818882 105068839679757446)) (.seq (.w4 177265049313545666 319125285039838074 130966057682403978 212587899755107414) (.w4 171919025201188418 8937829107049902 33005189758231983 177262829006950078))) (.seq (.seq (.w4 130957218630935406 173075845582361686 61154521172220589 173042941940009886) (.w4 22870827849946750 177405013886313406 212587788107583042 99293401323867718)) (.seq (.w4 130960878092358926 347419670627656739 131662168828746354 130966165155155794) (.seq (.w4 212589329957065646 189646795752934982 100284267452081187 296748282049399826) (.w4 124202699935124382 299862934 0 0))))))))
def a4 : List (Nat × Nat) := [(19,329433212583312517151203913184972001312832),(1520,344405969034916948692549976430859934326908),(336,111230030350667403091378224),(2206,212356968458574232749075907798450196062215),(2027,448397860851802355060593493505274807812304882458664992993199335948797435734769668),(1657,2810166151816435050086285512992560846169317383),(2275,42041744266960959958291010011717058700),(1459,54736066947960305360446524987376559191647787592923973062107667069675849760773),(1519,12756327502866302651238975774393483561283395751201327238340636),(852,42374051265903864306671993809852907659),(1922,448397860437690829329025074904396123985247986618157452443617640059256855244947461),(1347,99565079132665809273915038276768397676615990010957630726254166047),(1945,66632462188978578987206991311646343308),(739,4766923396072147470039509206401163),(1692,2810223328227624498796450880628175645508255884),(2411,772471299115578398558967764981489473099813667070955200519),(2312,6681699354663307752013103051270444759177857289569978443498068572501049348),(2287,1551066594266780000726880596759159673943574517668583137376)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177263327206903473 101688584313836470 170934897980967686 33285805700358326) (.w4 273811314234562462 177261115055875730 128570183324077634 183456906063579978)) (.seq (.w4 303258065440805094 45537796789444789 22879782684132274 129839586637975254) (.w4 212589329957065646 183456906065808966 133604315701907686 303228812340561610))) (.seq (.seq (.w4 303257133296456622 149116005580476401 107743602502766622 320251215014200966) (.w4 324191989260427274 273811275498196510 177261115055875730 101686758987338618)) (.seq (.w4 245631996203961094 32722009632081414 132226922632774526 175153213890438142) (.w4 183173764745073530 226491745053119606 126171856251061154 296748260642983614)))) (.seq (.seq (.seq (.w4 244535356904115650 59042668551802010 180921221801511958 177545751374927502) (.w4 99293401324000122 321941649790537214 59042667687158186 180921234690350078)) (.seq (.w4 139402348681175950 321946258423221918 177545751213319202 189646795833676666) (.w4 127164440500937763 238200159814887058 132365856270524006 175434688880250710))) (.seq (.seq (.w4 130959263108765594 300405412532883123 171211073772913934 234539035097866587) (.w4 44544401058241338 177268034326564854 177265392914833755 59041233994815423)) (.seq (.w4 179660571588627958 177403506146609322 128570183277024122 129833363201922278) (.seq (.w4 144336127771320667 212589329957065646 268183806650060426 20900515617243138) (.w4 322227660329521298 64250544136331610 61161041072166814 175433198557661230)))))) (.seq (.seq (.seq (.seq (.w4 99293401268295578 300443315533320958 20903457653333761 346151959458553398) (.w4 300408186959495818 212589330002546282 300443349826079562 80305403530941)) (.seq (.w4 244532023941863062 113505482538158974 131663955574983486 108862313569781390) (.w4 238202139770948510 132372775595086870 128428376390569610 101688584270189434))) (.seq (.seq (.w4 132408724458769158 218496224176965081 184024881198206598 212589330094953634) (.w4 347873111829320934 172897449719568257 47922246834258958 353568398573890)) (.seq (.w4 17381614535376902 40749458069455338 60591326614197018 102387538593253058) (.seq (.w4 179655834285838322 127863184371816386 124908440238232494 171212899222755226) (.w4 129834372724368418 64250544135284370 101688189105938022 347869753074193678))))) (.seq (.seq (.seq (.w4 104640115841375229 128426345004211690 17811940448181659 212587895642329230) (.w4 127160283139477062 145173822607394594 266631808148767666 189646014297736906)) (.seq (.w4 321942414287506182 61158575635762866 132366638060999598 103659677953861279) (.w4 175714467265317718 213994162319723850 104362592297620402 172058435555265994))) (.seq (.seq (.w4 273383208932941570 213995403376394746 131663955602637450 212589385792956062) (.w4 132373432838983238 226944815960985267 126171431070278394 107034912318492334)) (.seq (.w4 203439821439574258 107878375159044902 104219303536690830 132369807751974486) (.seq (.w4 128428376390575138 101688584348439418 138108593810901766 128428367769576058) (.w4 285348463968816819 183173760417211002 112810435515224294 139545001520864822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177262768746995630 101689323001156474 132364318785866502 263258179259437286) (.w4 128570183324077634 325460086952100502 296465175159151931 138557021536453114)) (.seq (.w4 23302484896059218 152213183727865522 212589330000581550 129840265296285254) (.w4 143914495120150195 313749460257674158 272126535982059010 270574347683040170))) (.seq (.seq (.w4 341218751337535182 128426997700301570 99293401268294522 325459266666696190) (.w4 129134948934848106 14289320008158122 143908297553028734 128569049454415930)) (.seq (.w4 346745949135244106 105068839481582073 177265397222804930 112839311483016058) (.seq (.w4 285631287527808565 345303368610549218 14294070025460198 175434624441324462) (.w4 99293401268295578 233308282259049962 284363911420650381 22447635835461250))))) (.seq (.seq (.seq (.w4 32722009376497898 137997361696804706 184306321674934758 152213183727080562) (.w4 212589330000581550 346745949135244870 242319235224902373 46802608762199605)) (.seq (.w4 496521861601646 226939202131272358 8937790737425022 213992074759573546) (.w4 146160273389718422 212589329957065646 125329763574550086 272090635626812162))) (.seq (.seq (.w4 149260797364997718 301961513517124742 175151723580948886 101686758987338618) (.w4 169944479413111558 301987562296906498 46805817286528893 286049093515152898)) (.seq (.w4 302796708349018706 139407012842767266 23292151240789842 169945737881265142) (.seq (.w4 129834372747432646 212589329957065646 189646795777973778 229019118719798762) (.w4 44544401025213782 143908297480929954 32728811637674926 183316177201725442)))))) (.seq (.seq (.seq (.seq (.w4 209914609154850970 136586443268890122 130963502263243650 129136577794610094) (.w4 73539188407078542 244537594508020706 113507814634621758 175435479117269918)) (.seq (.w4 108862249082096458 177546090497250326 171208883597906819 345440437927879334) (.w4 177263258316247082 144295326718430786 177269408902358062 183456910269027254))) (.seq (.seq (.w4 17811630203965670 345444376512630558 270854705992897626 149086727739998870) (.w4 279296704862686530 313774232552800886 345445385860358082 175714969743720538)) (.seq (.w4 325599445750188074 244535356904115650 107878456752016538 104219303536690830) (.seq (.w4 132369807751974486 177258950512026658 175439344610382774 101688584270190490) (.w4 319977076022119174 2790073296555518 177262931828350821 80158358961886074))))) (.seq (.seq (.seq (.w4 284222482440717966 299849343012377586 188240314293097390 129830769065134922) (.w4 111120469826145714 61435832988142342 284367098328030607 211117020349598)) (.seq (.w4 184296142593261954 8940676824503410 37232218078020486 11616093387302422) (.w4 171071642134979286 31737302417740006 129838457076908286 126034344472809026))) (.seq (.seq (.w4 3172003128738198 10486590188330383 279304074915807234 212587895483733054) (.w4 10520563495933046 25685371184422669 70379504730870 172339146952476170)) (.seq (.w4 173326237921776422 74102769447403818 23013012578569734 138984757418593822) (.seq (.w4 80151874489750446 177545862842091150 340479872176166002 33285118473864778) (.w4 77478790109008070 101686758987337266 21463446 0))))))))
def a5 : List (Nat × Nat) := [(2287,22107721380252606525799097685124940523981574094864),(1894,2821373699995939726748767466261305339833098380),(1520,344405969237785611175386613060655568216188),(801,22107832908479262147657285483995394897714065932360),(19,40214015207920566486255050583720919104),(2009,2698716877483185848903214732916344524141821968),(1630,170160127109498107167734997104014257143815),(1891,815637128757076789579462813381233952281393581142104423770560848453649),(163,74503437442062316767172860189732855100257783244492410105341390391248284161950856309523928885596669215340383933939719)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129126742224211821 59042441020903022 177546090542468118 282820106969878082) (.w4 145737515545333954 61434943929914286 212036120642191 229472884981170698)) (.seq (.w4 8937799056163190 212589570377060482 14288701421457602 145742299931676526) (.w4 8941367091237806 171211765523883046 23015224631825150 3174717607841366))) (.seq (.seq (.w4 225677169193582998 124909874755210818 138982116013840282 324443727006732334) (.w4 288838306522793094 72058864993790 300553915237339938 124909874849586946)) (.seq (.w4 33290040427222938 51581533188694367 148692332855628566 150945566938570214) (.w4 177403566427547282 128570183277022786 144752954341528806 127162812705611622)))) (.seq (.seq (.seq (.w4 175432309589346082 61152687164033866 107848320111021770 104641644984206990) (.w4 177546541514037874 269728702071280874 279302786283151082 493725856630342)) (.seq (.w4 211747778251259906 60590540428349018 129972872291617574 104080855487941470) (.w4 128428372049594538 128570183277024122 129833363201922278 171071603299910550))) (.seq (.seq (.w4 268183518659842818 171068798793744890 151086338786657202 266637774066749634) (.w4 64250544217067114 73677941375573606 212589329957064394 145737910564621130)) (.seq (.w4 300585500529594386 119984079743819317 105070926761103490 301256808090238978) (.seq (.w4 300545342343151706 138982717452914706 329822223283454030 283522158003295090) (.w4 298436874251603526 2789330320434746 41589678268155445 14003386534528046)))))) (.seq (.seq (.seq (.seq (.w4 184160628045971838 260295107881111407 279301914640187394 171212375170684826) (.w4 295344763173441766 171210966623130438 57633391032864998 260299612449511322)) (.seq (.w4 47639654874678234 55943153821877270 274232246705920266 45536040109150062) (.w4 129975694217905766 100981568228362882 58478868294208670 64952315878246046))) (.seq (.seq (.w4 91837415310952234 128426830247823514 188381051814220658 150664998262344522) (.w4 73680527100809350 177262936123311818 151222893230721179 222721561549278810)) (.seq (.w4 241719434619592946 207941604092742950 123639676723463830 94656434311597482) (.seq (.w4 181906306928544682 133351018770666550 91727017514701742 32302052028911825) (.w4 228912628043550274 91731067682751114 204985893443666421 151226810077487714))))) (.seq (.seq (.seq (.w4 107741125276539902 59322644533020466 122234226071900270 92119044915792506) (.w4 151366353560086150 62560178088380974 175151873808336586 101691101199274874)) (.seq (.w4 145881392583217338 199363780206760878 123327309069222550 94656434390371722) (.w4 199359275903028138 181907127362456114 91873381426861110 151370524080938625))) (.seq (.seq (.w4 221695495045718 5418563041034242 2049887154147538 3169396089099822) (.w4 148832258328560278 139123605137594730 283519593839132750 124911008784130338)) (.seq (.w4 177269262714999674 340700340490014274 109152116543263765 59041195358357814) (.seq (.w4 83533117494986394 243514371119450750 82825805111304638 73259564433872470) (.w4 115485508705815166 344323179780310994 177543225702550558 83530536222395898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 239466866025473595 102535903953361346 59322996778404722 58337495012017790) (.w4 180642268056192650 101974534740321366 177263400045190010 73257051819414450)) (.seq (.w4 344316814410974942 192181100481452270 58342721992332478 79870966385018502) (.w4 177405013704121570 285878889151142126 3448358375588234 78952289599910))) (.seq (.seq (.w4 40892802685142582 280596370454545674 180080924299434457 59041521965008826) (.w4 223571488372885130 125895097305205586 92958998765046682 51729588137199942)) (.seq (.w4 239468897452754534 58759870726999030 337564730781144434 73257704702546862) (.w4 92966875724454126 194253003445314718 29351065760896126 285912311443955478)))) (.seq (.seq (.seq (.w4 13866463097462998 249323549648159790 53972833227316450 100560154521699658) (.w4 56789322530359090 59322635955404802 32863782229837366 70165049006163558)) (.seq (.w4 45389087748196294 135183960521249898 135468746868985626 125895092847711210) (.w4 61857972343606170 224557170386209362 2789330310342098 192178833771664849))) (.seq (.seq (.w4 305055268601006814 224548898298727930 320426625762658014 196543048651971221) (.w4 230465190060820094 173744760974282406 224548898366624686 69559957898987230)) (.seq (.w4 65374833304999262 59041160998619086 177545755421378170 92958998814985722) (.seq (.w4 74385640332237743 59041161048295654 322784751801271914 186834781926921238) (.w4 124204237325409198 133071377730831626 97886073609984662 196545797385553706)))))) (.seq (.seq (.seq (.seq (.w4 177545751385937238 126881698440874906 2746930172593886 329828700227436966) (.w4 101972923111023494 337567780147236630 177268644090413134 104501427259248194)) (.seq (.w4 278705190180431314 32863782090773250 150523277275629158 216250184040910422) (.w4 260155684673226362 224552076642291306 96900490311664039 148971024529555866))) (.seq (.seq (.w4 125748952482120062 147431162935581962 128144375873479874 210339355439861266) (.w4 186835636771817098 326441989405216994 128428367774555998 127017818868485626)) (.seq (.w4 130960057660804606 82825946900141022 196545797385554654 224557170322248630) (.seq (.w4 329828699986659922 36386252285748102 331049842107809886 279021698095579662) (.w4 57633004398642314 238486452567512170 143764222721066162 66503095587639386))))) (.seq (.seq (.seq (.w4 129973473647337422 232854179656829614 177262132999293930 92959235039630258) (.w4 73257704594803610 28077878422702271 243975241600274522 177268292095381494)) (.seq (.w4 233590934054047298 48625659095614173 14429791153754202 26395406737408366) (.w4 211108392535374 126035830595198746 125749046811104358 125891807312027506))) (.seq (.seq (.w4 92958998770552326 308852804648668694 147281783919019338 330664049622451410) (.w4 45107436653315526 128428367897500142 183877525060914710 304771524860544010)) (.seq (.w4 143763355300070922 44122789612028978 171073501921484486 131241506931284462) (.seq (.w4 78748064543083202 148275587771995134 94789144456661798 81699913847082554) (.w4 78783631112345434 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2280,6957695059217382898956587570797503217091284749667300446016556238343585799),(987,2832368885889282676037903294949510172320702471),(2420,594279226911783558945027194944),(775,7849891741556780118852183711301772),(2446,329430719875221753518967839884338363711560),(1993,57450413351453808905050360737248162221405131694040009686720939609276895428624),(1701,2942744667334240608599677522688018040281131320134425722976),(1771,4315515459027977199751380486025565347691864210),(2276,179609875859211298264496372975246994667294121504530448),(105,7012966321526340690193078469052449380573086658921333558368484552968781855),(19,7012983179309204413081656462124529487679499130859987385426404452145053727),(131,104501291387242787610592835465604002816008489864037770046803795982),(559,311990297554653870091982636138881831366030454162540801599396770576118313544416821456726931039771958316034907927609996086289108156689771924896842540274883359314475407377682014136661040560188153873)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216956276563707529 73257051867255998 83531571369283098 76774234902564330) (.w4 107737697785678130 193163996022118418 2744945982116790 129136423092944990)) (.seq (.w4 224557170322249170 329828699986659922 76317307466616386 137573615971931458) (.w4 316589708065705974 187397680340738310 2744945884468418 128428367669428318))) (.seq (.seq (.w4 320392716987074594 109847952628846166 177546339661973126 92963963999682982) (.w4 319976745348957918 236651115342889039 51725023466821918 28217894570068159)) (.seq (.w4 222998552579866858 14425805323314590 146727574143965658 125754441372993726) (.w4 70302883265447866 81699913817327846 216956276545230126 128428372072142014)))) (.seq (.seq (.seq (.w4 127017818868485626 92958998814985726 51722029962168646 177265719524528254) (.w4 304063457629742495 13868756529251138 211125592851670 310398263640262130)) (.seq (.w4 53978507051603470 44128347319370862 171217606646759426 51731367261967102) (.w4 150523277187679142 107738007134077006 58759836348255094 14853803063580018))) (.seq (.seq (.w4 128428376390569610 92958998794145274 329828700138186298 79833794760745862) (.w4 129838272469470638 89161370362680242 316589708065705950 249322162332180742)) (.seq (.w4 149115159324986050 92959346686497710 124485578309733866 261566985243664698) (.seq (.w4 45388843040580334 494322037785738 35115603436963382 45388843075576558) (.w4 178251636668990602 221313705586002914 180501324542840946 47641785258155890)))))) (.seq (.seq (.seq (.seq (.w4 81698114192738950 309279132603454766 152075439834077206 127017818868487086) (.w4 36386252231347710 82825946900136030 338828963013528566 196545797385554654)) (.seq (.w4 61856962960626614 224557170606801318 319976745348958534 106722845278930186) (.w4 177264306263499066 79170710632440123 80152145015408706 108863760865101438))) (.seq (.seq (.w4 249322162366518294 131239471065669946 45396483911132118 73257051819414450) (.w4 338828791129640470 196545797385554654 61856962960626614 224557170606801318)) (.seq (.w4 319976745348958534 143766065344849311 297458343190135194 96905369441210594) (.seq (.w4 338830139748322402 196545797385554654 104503003370160206 319968567623092258) (.w4 329820853341063762 338861141004979690 249318262451538625 335139788928124554))))) (.seq (.seq (.seq (.w4 58478236817362322 122273632330123498 96900176830990265 80152145015408706) (.w4 58759703181593310 180923936224775182 186834781899134418 177403394484412274)) (.seq (.w4 73257051819414454 83530536222395926 108727649170001299 97888689199450338) (.w4 123922264248624386 83533117605352366 14858145295272139 92959527091639214))) (.seq (.seq (.w4 340657326303676126 315428350267171998 57633249352552022 141653392281763918) (.w4 173744760981884886 177262596836360614 92958998765047362 329828700138186298)) (.seq (.w4 339777898553090950 121249493251071102 59611983627226518 70441266974623382) (.seq (.w4 134342846965686750 79170238288301834 92959660442461074 104501427117164254) (.w4 329828699997283206 51729588212570350 177262919009764966 232292711627524299))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112107659722295978 58900440715954982 276202833661859282 104503003370169650) (.w4 148945698150877218 282539306366995922 224550582114652306 129830433973408870)) (.seq (.w4 55915899145099762 51722412135619850 14888596527055782 297457265139982605) (.w4 259872225502495394 183877525168393834 281236617839969290 44544800229498642))) (.seq (.seq (.w4 307164123411457086 183877525168394246 281264160665674503 315463645072007426) (.w4 3315261816507990 128428367709275146 73263627394420218 183598906487023058)) (.seq (.w4 335842763490006118 319969486778992982 320395745178494110 86771861303824010) (.w4 69602343850150266 178391949992068766 329968479934023322 125892662081033406)))) (.seq (.seq (.seq (.w4 287603708329266074 127862243931788302 70019883383982718 82968711707428478) (.w4 233704604595324686 279831652595209134 281273940032163402 232820864724570338)) (.seq (.w4 244957526354369414 171215519195006270 192463697362490110 338829383796461226) (.w4 103093493821150678 44545173895840906 132226952730707598 287604090768394442))) (.seq (.seq (.w4 177405116783335922 340657326191873530 320392738502419614 224554215542166630) (.w4 196725451815850926 59048814621171985 186835636538643850 127020992840017234)) (.seq (.w4 193163995993671434 180362179374584758 100419619186615474 186830813290497998) (.seq (.w4 177267957123849898 340657326191874998 130966010525066398 319973532579209990) (.w4 124485020812744031 32019069361917650 71822896858438 309276641585603806)))))) (.seq (.seq (.seq (.seq (.w4 45397802312865814 132086034840749670 82404215474294490 192462395907180878) (.w4 58759836348254942 196686638018663794 125893602656850862 340657326392544154)) (.seq (.w4 126037273560818846 196725451639825298 288309285479845913 128428367677817994) (.w4 79200122537577962 280842098309533509 222155600690741418 145316088982996210))) (.seq (.seq (.w4 213011980566333642 131241506880034858 60026594067029818 83810959151537710) (.w4 233704939762421278 177405013751434858 329828699997283206 183879135733422318)) (.seq (.w4 259871873213735686 48388289298370026 4722271458234149 279863434187965682) (.seq (.w4 45389087926854850 125330652703164006 183882112031458314 47077194532429087) (.w4 5560588950896778 280990944634011650 297978864247049706 280843111870693378))))) (.seq (.seq (.seq (.w4 45116168503500562 281267695220233022 36386243527777842 187781410872431722) (.w4 330102749138192862 145315844109700754 125050702391614750 70300370728851082)) (.seq (.w4 196963916746526226 216956276545226362 82826999147205822 271976989537142538) (.w4 193164292387703118 48349325351128662 36380741913610878 183601680911896042))) (.seq (.seq (.w4 104503003370296238 329828699997283206 320392738593246746 333199944515101447) (.w4 326161094352635518 73257051867389934 18090072922364142 170926824254940402)) (.seq (.w4 311531941679665938 148549383209813438 129554856073175314 128425524677514254) (.seq (.w4 224548898298727930 150520502707097086 59323386756174766 258611755630007894) (.w4 196718197406110734 85398692399225393 0 0))))))))
def a7 : List (Nat × Nat) := [(559,21270224108086299797119390176816349188),(19,22107832881254346300144051469414823107564437127247),(2126,2942583022056116980436703123573373861339505394690547785759),(2012,35352925669589738555435604962070438497543404011584),(868,2821373698333999049154160478034539541089566784),(2276,21925033674220129182677779904204955403722426941471),(2386,6957775954693143089913823657872510545018267040864925539042303927049257039),(105,345747988821690049359752292972147333414943),(2407,6681682504696590566049349569921111998092264346490184949203764364926640192),(2116,104501592859808995905408948921998237168938337336745624650388750474),(562,54283229448687225640170870154292733464024839026324365865201878320022410108940),(2241,104501592804628676370880362738851067933981814594896004929640742943),(2367,104501090636489848177080526898460303543833053076905071183789670472),(2364,470633334414549025247985300299885867743785523788523978058977638658705396167098399),(1397,319901816700738380433121803566408317247626),(606,178557936310144483090619881338027708725277885637301232980815069212)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85081255662651769 181342072764439514 316027844902328866 290276771504661078) (.w4 69174414795282006 70020184036543418 217933785332124378 77763464734516326)) (.seq (.w4 177262768646982270 73257051819414450 279549481836809754 77247425352402) (.w4 31596569058812574 352424696057482 173881787524650898 274086260929004114))) (.seq (.seq (.w4 170227212857974482 152070805547979486 120266804555489926 57637411113077514) (.w4 120299330447279346 284368554333772209 174450814989670835 51581533034846590)) (.seq (.w4 51158611956142870 34411460564288454 70375187087370 47641097994437970) (.w4 150241196606298282 189788435205655530 128427599039111134 177263236852942438)))) (.seq (.seq (.seq (.w4 290277669004577778 224556667852229562 47887492824634290 234540469616969130) (.w4 128848445683600970 84798843432965394 200622266786451530 171211688056923038)) (.seq (.w4 276480039522309703 130117930631764218 187116480408919002 171213852788462798) (.w4 105632343428371198 58478228250626358 120266783322216498 77767106743439334))) (.seq (.seq (.w4 86769194994698878 128428372098748010 224550538947136410 44548008585661950) (.w4 340665246138172066 320398519544784030 20868004069970862 51446185589800962)) (.seq (.w4 170232620180374782 152069345259098846 177265491745117382 44547291392054198) (.seq (.w4 14433158268880303 263954450233495726 136974211480880454 146724906902421914) (.w4 328839246868061518 125893602656584274 4299830458158730 174028198677644602)))))) (.seq (.seq (.seq (.seq (.w4 40322963592644090 21463126252257302 2890442285585974 41455722435121874) (.w4 47781827033497602 211593727509530 125893602656591490 57635998016801690)) (.seq (.w4 296992735449122034 53978056196035366 199113650934449262 217376118291371129) (.w4 199073179458143814 128424407717578166 44545173950893562 200347118497465671))) (.seq (.seq (.w4 35256005741321938 171207775226494978 178386216199459558 70307650604436962) (.w4 58904649738423826 188944031808430678 68471345871259054 128425764973388050)) (.seq (.w4 126034297098406810 133068018983440566 178953126089794802 107737074983308886) (.seq (.w4 193163996022118418 51198679699625426 311663720026809037 31596569058806178) (.w4 196543843168358526 332777852129840474 150523156928595186 329822223283462918))))) (.seq (.seq (.seq (.w4 319977075841502714 315502261286017262 297452717037653693 303930339379318302) (.w4 107033005303337934 108862974931437198 193165400539334278 177545751191820786)) (.seq (.w4 95212692659309466 187402142811755770 183598906354111682 44544034923451494) (.w4 360921153998510 81558648078142994 333621663019506210 183742946681097834))) (.seq (.seq (.w4 186975472339586586 171212349505475782 123922264352690402 177264280555165934) (.w4 126734746085532915 112950306304098306 95212787201287434 217337537674547934)) (.seq (.w4 80996657595846 130114365656993766 31605678823643502 178394041610607650) (.seq (.w4 107736692745112546 108862240446679346 104782730298594674 73257051821772374) (.w4 169242595915142350 123922264352690402 144613183256729838 54254831440073646))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143201015242752598 172054137285449130 112945504673925390 348260930157880586) (.w4 144611830218162850 333482664989500658 186975472203272418 315466861955851522)) (.seq (.w4 319972098042303406 224550539196179614 180361178663592850 61575217614759242) (.w4 71821829705210 3308054985901374 330532241464820746 141516962762791410))) (.seq (.seq (.w4 58479838856415174 177406456854026646 177263198190896394 33993349899920627) (.w4 47780379444323498 3308054872261962 124486335101997006 290279503139638250)) (.seq (.w4 332779789305322462 128427311127266570 130960079126072218 107598128478753602) (.w4 224551965022684798 105628894654174130 59323980280301198 169382208121800338)))) (.seq (.seq (.seq (.w4 123922264352658251 315468249283236682 319972098042303406 320395745178494110) (.w4 252136706038473479 335842527152900130 100419619117802674 186830813290497998)) (.seq (.w4 107736782944804522 177265998556628614 336018485776061366 91131249667149026) (.w4 58345801478768254 186838454160000650 82825946921508878 193163996016872158))) (.seq (.seq (.w4 133463135647765430 31042067381291486 96901813335040746 58760888655487250) (.w4 132228288628725106 177262948988028170 353581206279542 37647284623574066)) (.seq (.w4 183595994351345350 173499849217053515 20340426213493005 127719809720713702) (.seq (.w4 37932784029204494 44265820668758310 171072316395298502 288728139397272294) (.w4 132226948496951898 315466956424678298 129132257111905378 113370663358499122)))))) (.seq (.seq (.seq (.seq (.w4 224556440476783426 58759836578293202 177545751289206130 136415113916654470) (.w4 14428549774379494 290843681333641894 45391630390075406 73257051837501470)) (.seq (.w4 97888534819704318 193163996022118418 335875425688949686 329828700138185618) (.w4 173740530340275078 151646406992896807 14432286390950790 303931176715097038))) (.seq (.seq (.w4 253397884296037706 278592003608477698 45389087737586890 1763855076496686) (.w4 281272681777534998 316589704034324706 173464256568950878 107738007134086474)) (.seq (.w4 193163995975584050 104503003370166770 329828699997283206 315472857758898414) (.seq (.w4 178390853694624874 93246632923832862 73257051819412938 58480139476080082) (.w4 327849780926945282 288305371895010226 3315626827910610 133634881632666634))))) (.seq (.seq (.seq (.w4 129839110019026974 247492175593018382 319970599098586214 224556728244045858) (.w4 173785241214324222 110981463329152993 241832144195226378 327287986494441322)) (.seq (.w4 64531125661016318 193171164271675054 61575762937586742 124203069169406894) (.w4 3729682227628634 46942013878272138 234545318813697318 169804940244094950))) (.seq (.seq (.w4 297139181086380774 256779475470321998 15975438085981094 211271604837558) (.w4 58766480585591338 171071642182159086 122515701065650910 119563117163122914)) (.seq (.w4 104503097815272530 124205427059394594 340665155959982682 144611830198767190) (.seq (.w4 122556932758643602 78323953783217185 58486538997009806 58900419318318734) (.w4 85301270 0 0 0))))))))
def a8 : List (Nat × Nat) := [(2245,856077871510081409126195575201991519194635537630954132101708454297664),(616,104497675408818833254156883686062415954746104791021365205611593759),(1644,710572062702492798016086698323989771239458),(1414,5753891730807821210456850211499609075526893572),(2474,57676100504191869818588391752670001513219017637331118968374857033396531888162),(2241,179609875859211296436483360220653825671779023589998623),(1791,9736576748818033068700693383323793),(2386,99565079132674788831452482010629006571505830363934564474218610767),(2051,3840254883091134279376238939200009919918633679465069032391158551184046264996061036548),(1232,14684536111067124850826),(1873,1557204808703557771157690079359025025005423784772406050912),(1234,12756542090408773971054731779644878518676166477782762534486047),(2317,23112693350366738484917295113061886769079570800778),(2086,1551066593809960359845621416498605742251757534438774014016),(1824,673482905652448237814626222088),(870,7012983183423920195592360254697331952724119643876944142181196680850063391),(650,488944341049624908469971465933751356799327506701166257526595298745801429491849232860675047488)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82829421493687485 193163996016872158 336440698013586358 108862249095334066) (.w4 187397732047328278 113369340619328042 193163995975584050 150386053202382234)) (.seq (.w4 104503003370165066 329828699997283206 315472857758898414 133633090830373707) (.w4 253403987557949702 78325852011962814 59042642753162638 58761223622691830))) (.seq (.seq (.w4 177265998556632086 123921594124669878 333482119546079890 224552373004080334) (.w4 121952749994478498 110975257148329394 234577853118090378 343192091346675005)) (.seq (.w4 107738311929824894 180919834531007502 93242230533592434 177262064300789938) (.w4 224548898298729398 122552934067670466 150349980659158397 181206673944944902)))) (.seq (.seq (.seq (.w4 121674742324596254 58486607736804810 333481217628378578 186975472203272418) (.w4 173744211182036226 329823722227176366 127025348166093722 173785241214327022)) (.seq (.w4 276348308502552589 124210752946116630 169663373819580642 177268493914542798) (.w4 340657326392544154 320392738593252510 131388102739534599 70160414898594326))) (.seq (.seq (.w4 180642336684574342 179093854921756154 134338066706142070 232261698631175962) (.w4 59323920200443058 177267291227495158 152320558929613750 3308054955368210)) (.seq (.w4 316455653655381002 136024541326804106 135465444041885730 177262974761242250) (.seq (.w4 152348621332194083 36380741693676318 90995211111304854 189083828579665866) (.w4 175294007260679786 135465444087893738 57920255301620654 4714738387586834)))))) (.seq (.seq (.seq (.seq (.w4 131378615075413122 45107436652494879 1055537645690498 130818053197336302) (.w4 173468641877366238 63404298018033074 44549022261644826 190634741304200642)) (.seq (.w4 152348384834814986 183877628104614150 297695005651963658 234260356254466318) (.w4 152348363411621834 131378546333524230 95219109474409206 125895101557056290))) (.seq (.seq (.w4 175294007301572642 135465444042149610 57779487731979182 134474672397419850) (.w4 97327302818860306 297456414811295978 23724379506810962 173462882311536734)) (.seq (.w4 296752684582243990 136031640907744394 134619507275533210 93242376470205546) (.seq (.w4 98166792631421242 105484901503929750 195556881165650934 179372065709558614) (.w4 99014593523946798 135891436018665110 73259255318782754 177264267812087250))))) (.seq (.seq (.seq (.w4 315468429697033094 251292079308048891 195557482495025670 98167187804198142) (.w4 83107430419598078 70018710841001598 93247977047001046 179379586269384138)) (.seq (.w4 176982857115964330 126040198609048478 340657326392546222 131246324967908510) (.w4 335034368105844638 73257051867253586 92965049499883758 171215518269671134))) (.seq (.seq (.w4 132082852434485222 55944146029714434 59606400338561470 190210536001572426) (.w4 272828381069903514 177405305870424106 45390741416122606 31605665789055766)) (.seq (.w4 128426954644981182 41416055194062554 127161627451524682 187115131699794690) (.seq (.w4 31597144659793102 263814180752658110 131804740334324366 73257051819413058) (.w4 180645343191698970 82968032953177190 177265998682064526 230459421815153918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132684229419538670 31317069801394173 33849013281820214 307169375941492738) (.w4 142781083432584458 23714994915184674 319970599098584606 130963085603180026)) (.seq (.w4 321345620904969226 139964817600218698 287350859225173938 142780739672017621) (.w4 31315545139651146 321384051195842102 145034386281399742 130960152237379618))) (.seq (.seq (.w4 321348867900245002 297730158902183178 264660684710552634 177267634762089482) (.w4 221177731371829902 183882305419157306 71990508861459162 79878693282055822)) (.seq (.w4 132649045096859262 233700013423010706 287037906521494446 180646331229472802) (.w4 208192680571640046 141090717244654242 208257408774508426 286331414578794497)))) (.seq (.seq (.seq (.w4 307164003022210314 125193449829892774 208224015517818442 173882440321140050) (.w4 59605004436574978 287035922301521362 125895385132374058 183738303906252834)) (.seq (.w4 107595946758969842 230459421815153918 36384603012405486 329828700227440314) (.w4 23715706881680262 139965191000753394 49158923319840690 308850138360516222))) (.seq (.seq (.w4 142779940987936714 183738393968054278 47926339772023818 49611238103385682) (.w4 212268831900631054 44544035900555794 83816628404159874 327714425088708126)) (.seq (.w4 21187346490137930 41728676079403550 169945712111457102 187397676045767370) (.seq (.w4 125893731374405774 180645343188027426 107595946765001618 327849780929562934) (.w4 79878693141813746 177406456906843774 319976745348959850 51728244682165947)))))) (.seq (.seq (.seq (.seq (.w4 23716025708905346 142641471225660658 170649416703741878 107603978306261710) (.w4 230459421815146438 128428372095605234 130963085603180026 320394405099277930)) (.seq (.w4 132690032062309842 58338212403942589 77345418260711038 33995062517532998) (.w4 239294127714665986 340419187381703506 211748543468277 71633929045326))) (.seq (.seq (.w4 128705397369283230 107877357246025854 189927042329025102 217652323239925010) (.w4 130963085708957718 44545173984579522 79875792603019 129129847724514622)) (.seq (.w4 177263159535537730 71633773960511 51729391709788410 333763487093162882) (.seq (.w4 70020184026324298 216253156038739598 169242050439486782 67911548464861410) (.w4 170648617751216802 133071588113451662 287601105592979638 177405013751434858))))) (.seq (.seq (.seq (.w4 319969868906303042 224556728244045858 96871354321937298 141093607832095198) (.w4 261570722011087738 210336456399987906 235249332597361286 178951713029165282)) (.seq (.w4 173464565943832150 131801768136083046 29204743818544574 231725909120583046) (.w4 239187319561323702 207237611645503058 41870714939049302 37929906310938634))) (.seq (.seq (.w4 171214239390958822 36382219359425278 131804942128317706 125893602656587698) (.w4 130966010475907994 97885450798435926 83530536335905890 64531426431411770)) (.seq (.w4 177546236457585526 340661943452243410 59152109890905246 336153640741832342) (.seq (.w4 83533117528677890 270290609360510467 329828699997279150 224555439619646354) (.w4 219128710 0 0 0))))))))
def a9 : List (Nat × Nat) := [(650,57224257038401578059438451218605189322212840310708716993949514345735290355776),(1666,10304097980428945215698573372661884),(1725,343044507442820500883232674703755372011592),(2276,2676395712185074335877910875068236662206627871),(2367,129363733591824003411320989),(1479,4103682883295323112888788168208011490792554513),(1212,39050230748052937956714360183966548106),(1213,1282544570938117132297284583428),(2418,4103818996240631043354808435336099115120828450),(2043,1557195080309252713996891245969966980375537279561529622592),(1920,1557195080217841959433099455523514320645864000869012488330),(1671,12756542090408773971069706862407710082478841524534777609781312)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 277183039673409337 71513662234394 131804929383662922 208261909939556274) (.w4 178388041464617433 177261673627719306 59217533853307826 178106557926284493)) (.seq (.w4 308433376432821178 78324108144221218 58900440680958858 199221145410802878) (.w4 177261767931660174 82826204546141082 193163996016872310 208188106307343286))) (.seq (.seq (.w4 235252961791774594 320399288516416430 287603055496203914 71255533889460462) (.w4 196547081657064962 73263627462189038 320395745168401874 44544034881375882)) (.seq (.w4 21184739454553994 41730467036466614 183739923003024486 235281858387450094) (.w4 105343369715457569 127163499897884686 196260916664274450 73264044014113522)))) (.seq (.seq (.seq (.w4 187116209693199898 171212349505475278 123922264352690402 177264280555165934) (.w4 297317219263223031 183597660769686478 71009778883692494 97886211003589902)) (.seq (.w4 104780853330774010 196545797499326038 187256994391987446 123922264352691398) (.w4 177545755531616238 340657326392544154 287642019528385694 224552072427802541))) (.seq (.seq (.w4 187397676086891767 124204220322617866 180640442580274074 321375783687595279) (.w4 183879135843524410 321410349322797730 357837384516693 278026910432298094)) (.seq (.w4 232152433541452622 281269950163653378 185427290940448330 129835845897620966) (.seq (.w4 71992836839642210 177265998682064526 133634795843949490 263822607572209886) (.w4 82974917896374926 79870661488086402 335035596210636430 177405013800851862)))))) (.seq (.seq (.seq (.seq (.w4 73263627394420218 224550539186087378 129835845866169234 236935283348772087) (.w4 119559698319350282 119595471206811682 59043089441563917 119563095880435326)) (.seq (.w4 150382299230833294 224549851849364398 141233284413691299 71997410982958282) (.w4 333620017998405598 327849763798059666 194858184635782390 177405013751434858))) (.seq (.seq (.w4 329828699997283206 194895014064101614 126734123316216385 277183834391643190) (.w4 170227212914726094 288723681148211934 293653040921121602 104502994746674578)) (.seq (.w4 320398957814024226 82825946900144110 196545320769357446 183601818376803746) (.w4 70306214998414442 186830813466527374 68048751206272458 71848723424419330)))) (.seq (.seq (.seq (.w4 196545320769357446 270292108216016387 340665155985020946 193163996022121362) (.w4 224552609236194230 59043101351322502 141233391808617054 188945517929632790)) (.seq (.w4 104787347319624902 107740309150042770 196545797385553914 177545751339406754) (.w4 340657326392544154 287642019528385694 134619417080439725 71997393885923314))) (.seq (.seq (.w4 58759703201646538 129836103388302074 340657326211798030 176842003667030950) (.w4 136025683870945034 177550406941091142 261528456322552750 36382348249212098)) (.seq (.w4 131382265783455326 81701979865293998 340798506031324214 59604110937753914) (.seq (.w4 70581987204597398 83536613852514258 176981267934416406 95073780588942242) (.w4 190494012443264266 224552128180066330 335733429611204234 331125535404658406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18226739798413545 321382642486805494 36382026038056034 35854200189289122) (.w4 152349171130762165 185421733302044226 41448915009995770 47639641987023914)) (.seq (.w4 131379555650831678 331089049718293746 73257704659158630 183596153224111570) (.w4 45390741416252518 329822399524704026 319972089413309366 169945165725797114))) (.seq (.seq (.w4 35817693156549690 36384766097163730 125190005507302318 134619288193140986) (.w4 71713466316294130 59604110968818214 93247977047132102 98878189606735306)) (.seq (.w4 183876430099320602 177122263126314726 287602449950380962 319972098042176402) (.w4 329828699997277690 308285474737660819 32863782069146358 143345669592515458)))) (.seq (.seq (.seq (.w4 127157036135422498 150103384069574210 151085540016721678 137122276167586734) (.w4 98909074766759790 90010125812173881 127437961254338562 14425620648630406)) (.seq (.w4 213012500172312050 199497947486818282 177543148636932258 67344720042463174) (.w4 3310700458608706 335029656218048554 128706870805205010 203862081011520458))) (.seq (.seq (.w4 125895196231668686 329828699997277082 129837366071199686 327849780926942718) (.w4 135607422790474226 319972093747209106 216111284867077795 51721574587767362)) (.seq (.w4 203862789545067430 1763820892528622 276346642000055762 142076730144788706) (.seq (.w4 82968290757252198 58478864115896338 133208133780969878 180646790591091522) (.w4 63553041565551514 224553794769454734 151082941602664206 319972089585537194)))))) (.seq (.seq (.seq (.seq (.w4 224410436239855242 143345669592515494 127157036135422498 128708232227000510) (.w4 127017819078467550 79878693111531830 133208133874681470 180646790591091522)) (.seq (.w4 63553041565551514 224553794769454734 281687330796408590 56933534713189474) (.w4 171212461055213578 142079075248447470 129840097781031826 240591748117734167))) (.seq (.seq (.w4 143345059850292194 235387329855298334 56928801812845774 41587938546483206) (.w4 281691389414147226 169804974622970626 142078370770919406 58479710085256290)) (.seq (.w4 3309862980491670 180646790635261642 63553041565551514 105627331424227526) (.seq (.w4 150103663429486222 177268644202879214 199468983508997042 276348128025973710) (.w4 73257051819413730 70022310185735182 177403566393853566 238623549107774231))))) (.seq (.seq (.seq (.w4 224416067761279166 352258238251374 232151793483187362 147846310212080386) (.w4 94508116229562910 142076730293030458 230459421840970854 133208133724474986)) (.seq (.w4 340658279745529138 105627331424232606 224553794769454734 151082941602664206) (.w4 319972089585537194 287605104215891951 135607422967948446 177268644216379890))) (.seq (.seq (.w4 219875919139906438 21182359963763586 127160188515844106 173888350504420514) (.w4 169945712111457486 324619450328092802 287600839261490314 73257781963985730)) (.seq (.w4 335031198241984026 63545507972977678 144755638871983758 230459421815153918) (.seq (.w4 177403742482009706 177268932156657834 228038693645525894 292241396748846590) (.w4 1759766459256310 268271702 0 0))))))))
def a10 : List (Nat × Nat) := [(420,43850312656616670499497197670014979622462794424416),(2371,209000673560829492258974466713430680787754347264438102406791659616),(2283,84751620806796083658077388860093672069917886992511768928691822606),(849,189338635863090322746265328469718755125488996949393438),(1920,12756554361599991658310791602348067878282316547696387376807966),(2276,326708460960092082016346542366728108179520),(2043,2676409326637296450297033271768012126002085919),(2046,6283786620625274411844129101576032592801317647596993472229586441186238826836522000388)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 281270512767279097 183877447835524782 327849780929565710 177406456857303538) (.w4 147817981416640138 32587576074148866 288023643474462142 59609780315947674)) (.seq (.w4 59467393598295526 217660595521789514 183737126982587582 150100669843967690) (.w4 329997127236655342 127158878592372713 329964760372288034 82970262094289590))) (.seq (.seq (.w4 224553794769454734 169802681116331790 41587934266331878 150102138570216270) (.w4 329998188093575110 127158878574153705 287039826423912994 32587439750191838)) (.seq (.w4 17241645860988066 351845868570194 40463301398561950 170227217209693006) (.w4 127017161898529498 129835944553680838 82970262288010954 150103663429486222)))) (.seq (.seq (.seq (.w4 95073587316594926 335066185053966242 135607422961520833 187120490783413166) (.w4 335029372846679298 95076224438705838 333200421322952610 107597522924144638)) (.seq (.w4 58478228224804806 129837465015624806 125895101600306190 329828699997277082) (.w4 320393030581688558 25517447901811630 146860546230649262 150804730717079914))) (.seq (.seq (.w4 172477590968149218 14425620480821951 106753282662403898 177264121566137038) (.w4 20304336675873670 171353087051760878 42715376237873854 8233780896007106)) (.seq (.w4 203013829216506830 126736253909410238 58904460888311438 128428659895376846) (.seq (.w4 142078370770914202 87330139232998502 91975236529621726 133211913366079386) (.w4 150107039281255234 58759836388500946 287603055541294450 83813548866083054)))))) (.seq (.seq (.seq (.seq (.w4 319972089585542302 37930224178863055 268324480530062242 171071642139823634) (.w4 152076968826573534 173459055562921166 144758756831334090 73257052022841618)) (.seq (.w4 183596389636187602 82825946900140202 113370663408045566 196545320769357446) (.w4 320393030651027438 335845340597130158 335910610073885334 59471499522672825))) (.seq (.seq (.w4 144723234286147606 152077114974210374 183602561335501838 173461482106459238) (.w4 150099681789814090 63406084954465746 196545320769357446 320393030651027438)) (.seq (.w4 253373172420907950 59043102322140506 188950190786022422 104501315368195278) (.seq (.w4 193163995993671714 106999406958023606 73257051965952970 50746003080521051) (.w4 492583391790278 56789318213240326 332251632885638374 253405550975329625))))) (.seq (.seq (.seq (.w4 210333978151291058 177264568354670218 82825946898173434 177546236457585654) (.w4 29626072554448219 30612141148673734 70298386356699522 59040529621387858)) (.seq (.w4 108868906223472658 171073501921349138 188944719137805334 51731165554218190) (.w4 94508116229558378 150951464017922342 151088310184643986 129132252816805370))) (.seq (.seq (.w4 126035714474969394 335874081149617930 193163996012678134 135609346979074998) (.w4 150106596904081646 113408996015547282 306180545645714465 271978518522300046)) (.seq (.w4 188944718949061654 104789232946056162 3310790687918738 183594289187328946) (.seq (.w4 133211019955211862 58761051847206218 287603055541294450 340661943324184334) (.w4 319972089585542302 123925438333494603 140816105672738702 193163995983455562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 320393030709745106 177545755531614446 329828699997283206 47787242963772307) (.w4 170925681755227290 128008715277243126 181624235076160214 188382881390595718)) (.seq (.w4 58900440692755170 129832147686983770 50885721597643918 212168148410368006) (.w4 279585313664860210 146447391870091266 178809957782064694 128425464340225186))) (.seq (.seq (.w4 188521789222882810 113085597818885354 177263412940836794 142920210341995891) (.w4 97608240748236866 181205960972371894 128431735088817522 82966894812925434)) (.seq (.w4 75227252087917450 129129671425853086 58337473578212574 101686028744855122) (.w4 141655471143323682 64675106035404478 258609539383365770 59041822659250718)))) (.seq (.seq (.seq (.w4 177268932156655242 4012454278833030 15138439238065026 246787654789825330) (.w4 96620647487833266 148971991049111886 177544393996313114 333197977408833602)) (.seq (.w4 131240489123514598 116041849573546878 177266801652601874 128987688396065650) (.w4 73256965900274666 58900440715961502 287642006751611802 172343330253119037))) (.seq (.seq (.w4 128010291467064082 23859361603586774 177263185296298010 336688416657706562) (.w4 131941397723681554 23723773727416986 51724946293334354 336716169868124499)) (.seq (.w4 312797033046545186 222580732782151102 145034008401216378 4050122112962486) (.seq (.w4 75610783815597 44552922264832418 125893602771009650 31318116896703398) (.w4 177263185308225534 34416823855844930 311665815810282258 246783308279128726)))))) (.seq (.seq (.seq (.seq (.w4 127158878472050422 177549118356529490 128566884743056962 64675105818610402) (.w4 333199965883276438 91135415832742118 177262060133879442 73255660187749370)) (.seq (.w4 124489865541264850 58479967919345098 287637759009687162 80408239087369) (.w4 149253465787409538 287601410538802906 104501427071685550 257481208673668678))) (.seq (.seq (.w4 333199029606616058 212873343260100838 58900440700359602 101688537096981990) (.w4 180785432133701266 73263640357577606 19043523446646226 173887645860038058)) (.seq (.w4 307160927902171714 51729532359118854 171212375274750886 31596290051057011) (.seq (.w4 337281825521861874 71006591197522 169945712111460050 177267643506823886) (.w4 64675105869073946 129833436222135446 258609075560064254 59042157521606562))))) (.seq (.seq (.seq (.w4 266349701943461514 320394645647594514 287642307399321634 55661687394605441) (.w4 50595254030638926 337002661340972346 174308694512177978 212869391889665602)) (.seq (.w4 36803491029652402 27345729329628490 50634831934587678 42292493585678809) (.w4 127581193996013554 41869417843983774 173886761228375134 172479034265378722))) (.seq (.seq (.w4 147148219046368006 128426864483306166 59605004309827142 212873338965132954) (.w4 58900440682533810 142500712192349374 23718817336332502 33847892248039454)) (.seq (.w4 15129908227048866 143623554024934882 89161689337890746 97608240905389926) (.seq (.w4 127019425108396726 82966894812927210 59604622033356430 128991661360350874) (.w4 70094990 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1562,945862961489612070177934368823),(2307,39280465988577829110217539302701666616960963657862),(868,12706337546220320535573260698721833278251950055494910414159936),(2276,39881403925792490480511052533859942464),(937,31583850600916242473662255867276259059525632183994281068611647109386657676777083701051396),(28,31583850600916243660877225390896468471470351835051274060391640200167958707099186653134852),(2132,83233847043817848721003668276930199575222756673668869399339069530266673446922),(2396,345748155015781576664635525101075963305989),(2043,1471371587662742542247390783006213430668949830240490225695),(1739,2367029452418855129738606384537545999077177093158688560650729805324448269529207531322873257723284328821284881),(685,1301290973940758886615067804838342639259126615300414578332800140917411613756358080631101356045722674526261918936487567364),(534,26393316547001283635655745279096950639315977240046991236757495287175425470614134773146800883982734461452068696085022256490738825856003687532480467968004)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 177263296864389209 328974169201215579 244820134680765575 246787676248277810) (.w4 83813557522334898 128428376315332698 177406100450641986 131239505390143486)) (.seq (.w4 58337473590270846 145174655751623870 177263494549671890 237603010036958146) (.w4 186556661224768234 493859123958958 130822013156270962 96480768959782642))) (.seq (.seq (.w4 328973881223611810 149115447125148582 287601487845593310 204142898812489282) (.w4 113085597818881838 258609075560064254 131243972217735710 103095619973746122)) (.seq (.w4 124488963556443774 188244248493366674 128987722756852990 180783800027909098) (.w4 329820539585893298 186830813290499066 340658279875679470 171778072884781958)))) (.seq (.seq (.seq (.w4 71513611511138 141098839034495874 141375078528651182 124204632481140610) (.w4 104646210540474002 333202500067331670 177405013751565930 128566884743056962)) (.seq (.w4 257481431906715878 186830813290499066 73263627391800558 117068183739770322) (.w4 125051363891289421 232850614894267162 224969852452933438 5419031148700802))) (.seq (.seq (.w4 104501427071685554 151505665136070214 44545650689645718 177262936087138510) (.w4 1340921161881303 1486275582951474 128429235219006442 86345513665629766)) (.seq (.w4 142217012301466482 58900440729196702 177262936240624830 232855949160519383) (.seq (.w4 32023884108729826 20900550250795782 100419387074352050 58337473578207638) (.w4 257483858526409494 151365404351335418 58900440729196702 80720832156373934)))))) (.seq (.seq (.seq (.seq (.w4 33147868386105474 183177278021370266 56513108985583626 263953161570288594) (.w4 128568946258150534 59463407830502114 151505879942106830 73256965903293590)) (.seq (.w4 177262592674173134 125752813549194750 59042157525934570 184409350572148362) (.w4 56512735367336658 51445627225179090 263959436666799358 330525828997251746))) (.seq (.seq (.w4 204008311715598358 128427500257610294 91131447260024314 133354330221382770) (.w4 151364927575496362 210055325016332446 107883142632117174 188523567275902606)) (.seq (.w4 144863383258205002 127867037096025094 69174620980057006 51444802793806127) (.w4 239330964615402618 775106344060258 20337204890107906 171211576294572706)))) (.seq (.seq (.seq (.w4 169101257115374310 220615335413485074 128426804478677126 133353110365998662) (.w4 151364927575496362 210055325016332446 107883142632117174 188523567275902606)) (.seq (.w4 69564128293882698 230321321419934290 232852341433501530 105203203325631826) (.w4 117029631947247526 125895101600306094 329828699997277082 91129669344234314))) (.seq (.seq (.w4 58900440682531834 186830796110105458 85747887417922798 199605567602362174) (.w4 212328201134710 48625659119601062 44544912001663886 149115923864031326)) (.seq (.w4 125893602656587782 127439786502951123 145321749619707431 213297938241786798) (.seq (.w4 34419827156128530 328977960521925674 128428367834189782 151786865239558535) (.w4 85779501590190230 177258989031588738 172479020108320322 50743335828129174))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28077131098948546 328975375855583930 133634873158602838 85783929544052958) (.w4 129130569138246574 131908829982562210 141090279406768894 139686271618846602)) (.seq (.w4 151507795387289486 260015784879656530 124204632461740714 129129838990790290) (.w4 212871715595294306 180781265992099070 125893602656719790 86344895209606042))) (.seq (.seq (.w4 58337473590266738 204141541538597234 59042668697290542 101688588619417226) (.w4 94789582597195810 226803003428407950 94508124770604882 319972098042170622)) (.seq (.w4 58900440932754590 117068183608169662 71401734084945 31605605935941054) (.w4 144752804026716354 258608955348553162 99159729001667762 212871715595292266)))) (.seq (.seq (.seq (.w4 142078559821961042 204147584611061946 64671656991066110 186830813290498278) (.w4 128428376390701998 128573761185712162 319976457363592430 90849809042410751)) (.seq (.w4 176980198653893122 115477257837581226 125899851940956394 56512516270233291) (.w4 311663170269545626 32863962368254614 224974180784639630 217851517273422))) (.seq (.seq (.w4 328838353705304066 5111770259197578 134474685156753574 307448643334898454) (.w4 6967255158817562 339117314139423642 130538029928222146 328833143915455911)) (.seq (.w4 339111120742064798 125189988233318138 122797201740336610 67631512192884294) (.seq (.w4 75086544652930494 23716407930325306 58759711772576494 108019323096075926) (.w4 105068392963443702 128432469455998402 188382881369624058 129834432718902174)))))) (.seq (.seq (.seq (.seq (.w4 101686286657195750 44547411829918466 90850174078881550 340661354899245090) (.w4 319972089396143262 195133642391069827 53982342496715426 71401718089034)) (.seq (.w4 130960233730351794 52148490062595314 242567806586096879 54535791789933514) (.w4 134907231438709198 92679452277019690 69884484581920158 98168175614564866))) (.seq (.seq (.w4 70160174193249090 59322670352106146 108160069195728518 257487870078159870) (.w4 116464422815337386 31605601486964170 125893602613462258 188382881392036762)) (.seq (.w4 129834471373607838 101686286657195750 90850174347840258 340661354899245090) (.seq (.w4 319972089396143262 117734779632657539 234544880714845778 122374396583807694) (.w4 58760437636467430 70163421173843614 264243780585588694 124203678992769578))))) (.seq (.seq (.seq (.w4 177405013889453846 329828699997277082 188382881447611930 176705681536650058) (.w4 311638019964605350 294080230165286126 107741705077724202 58760437636468118)) (.seq (.w4 70163421173843614 307730582155626454 135885835402546258 95211425702415598) (.w4 135184621900473474 113092869202577942 125893602612415234 329828699997277082))) (.seq (.seq (.w4 101688584326024774 135605971116303250 319972089396137706 212031186231400139) (.w4 312512890752015106 56510201229411238 128424717203734530 135883404490900926)) (.seq (.w4 195949193252507378 135182474518011150 91974776992629410 257483244423417398) (.seq (.w4 292107806341138370 64671021335910058 205271148048090766 176982865709829902) (.w4 188380231386469278 177268644196324582 298423222 0))))))))
def a12 : List (Nat × Nat) := [(2337,25812680713543180487211980861268404003136886351549708363767822),(905,1079557465668652625655669956761),(28,3855450512807158650009426927599666561458760867271868507429616508852318040683794759711),(1515,952331591748950687128405489784747432031120734352109845104291244694178765912514588),(645,581893783033669460748003418259),(2214,164635146492150981193351809182458455428415636352786460),(827,11048974185614660282523724122208982666605738292947599124324380),(1728,7013023617172425059916322341399388538313266116360146006789828601073336332),(2276,1471364104317807426450022136248532481066824683917618446364)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319969868906308497 320434142186113058 136730831595837765 149111809168841478) (.w4 297593424461366538 132790375238015994 251012390866066050 189089755786187522)) (.seq (.w4 152211534470780498 64531125661009874 266488287571020630 58759711888184426) (.w4 80011712547194494 333206026217785566 126877682656021590 104501427117298606))) (.seq (.seq (.w4 124909874755209250 180782816440031130 77907964505689706 144193440359556215) (.w4 40893691561181594 145030130192155914 145321088196347474 355642754665958)) (.seq (.w4 251991583205695362 91412286523120254 189929275714112230 59604119629272338) (.w4 171214252286346902 70441266913284830 91974029826527462 144331901559446934)))) (.seq (.seq (.seq (.w4 177545755531612174 175150039886007802 270855784004260730 129835850061514446) (.w4 172481330989468434 310401175770039802 23715484461375026 266494957687341058)) (.seq (.w4 130962720582341550 340939543320823026 127157044447084998 41589368770592774) (.w4 33148985195037850 152216108587488002 212589583411774730 83814896603333874))) (.seq (.seq (.w4 238483571791824750 174308690182735162 128429643470930330 219098494648389318) (.w4 169945742228528257 133068019145969894 270855784051053486 133771706660722771)) (.seq (.w4 183874767776064986 212587852533798994 141342309031281906 219062193567638446) (.seq (.w4 131241506909790986 62983958203403034 251012597010335470 283802984517672026) (.w4 107736396495526314 98167187804194686 60307875720792874 59322670314882694)))))) (.seq (.seq (.seq (.seq (.w4 70441266913150922 91974029826525822 104501427071685550 124909874755209250) (.w4 180782816440031130 328419731705499242 340658967070443686 64776489824101534)) (.seq (.w4 256079485877554386 307160292132456174 21187470974586398 173882440321139230) (.w4 169945712111458770 148554026210103526 177405013624686462 175150039886009270))) (.seq (.seq (.w4 180643053968495482 328419731733550098 340658967070443686 152174470092760222) (.w4 45388950265733194 141234706106225770 256075680494588082 60593259289846310)) (.seq (.w4 61012722796661750 70159448329356934 68196313277728726 73257051819414446) (.w4 61297663843177330 99046384787330062 297452965931983945 323349024627171866)))) (.seq (.seq (.seq (.w4 99013356534830186 177268889158354814 175433155750070306 319977075801266074) (.w4 328455891014849554 327427426876461145 290416005552083758 297594725572871330)) (.seq (.w4 133775614963417182 14852450188723658 177264473834593686 146692511099066266) (.w4 147704949747425862 56225870036668070 183456940574443062 175434624441323750))) (.seq (.seq (.w4 77902162080241562 32863782071373450 76182149007872182 327428470409601102) (.w4 308857530102255690 71539167135138 261565842960094634 129839195796738222)) (.seq (.w4 60167799634987334 80011055370012806 232008199887849426 128850962447799218) (.seq (.w4 177264379265881342 59605399614852682 306884765711665390 195416087907077770) (.w4 180780991138170558 79870309363944534 232043977073304830 140247602320053465))))))) (.seq (.seq (.seq (.seq (.seq (.w4 274512381635136214 232010042505236394 124488980860309106 238770514287857298) (.w4 292951844502439830 70445076671173886 97886211050899274 60731234962442026)) (.seq (.w4 58478219615471254 79870966405204202 83531090525887350 125895097305205330) (.w4 175157869582289818 340656961138660218 99716472775447566 127869785736422278))) (.seq (.seq (.w4 64776876195128438 256079485877554386 125329845142358358 145278251329194906) (.w4 123218652948693414 112945577559526826 120827134630496914 23859168379996646)) (.seq (.w4 297598496554159646 183878173664286618 326831320771003402 132226557669607302) (.w4 232576218024314674 183881661198569046 177405013657849870 175157869582291894)))) (.seq (.seq (.seq (.w4 340664868114207610 129835850061521798 32870579865625718 141234706122999050) (.w4 238764939419390130 107740682872887450 58759754758556382 247348573252945534)) (.seq (.w4 92959660225275134 73257051819414446 180638436878652274 77907964505689706) (.w4 192740821636646591 32862644035322698 40602866599396618 130819135541415970))) (.seq (.seq (.w4 199502547423790982 7531596781655542 13582101799437906 107734558074013318) (.w4 173888453313889450 152211628937517522 124203678992770022 183597660810583446)) (.seq (.w4 80151853031428126 125895101600306094 127025648564767642 61297663890232178) (.seq (.w4 180646331229479826 328414831175865362 45388843096115431 107566054819825254) (.w4 122660007628311982 131100752210365578 67775074736117014 23717713725820578)))))) (.seq (.seq (.seq (.seq (.w4 41728676054499898 232576218009372466 129131831897559810 183738402670842086) (.w4 73259280955413422 61297663890232178 126878808028025870 342175447812998386)) (.seq (.w4 212587895413345518 150520502665913855 212589329957065646 190069423717975282) (.w4 73259276660318166 23718326872806418 342243797138081470 67775599920879657))) (.seq (.seq (.w4 342207495844333310 125895097305209606 61294988030446490 77902162080371726) (.w4 175153158027812822 39060303359941383 129130727981384614 334920332156666978)) (.seq (.w4 334930257810366725 152214691409110541 177545686815282282 177404957913715730) (.seq (.w4 58761189420475923 73263837938126766 77901242846088670 152214691266630930) (.w4 177545686815282282 177404957913715730 39056257320527375 185150626441398150))))) (.seq (.seq (.seq (.w4 23721561906418838 39768560654418954 351845905138806 173883144734311578) (.w4 171916028358498770 183881661198569046 177545755531613286 73257051819413058)) (.seq (.w4 129835850061518746 175153158027812822 320398914621741830 334929802828916178) (.w4 249882488010639161 101966215209753034 121951173946740202 189082901051280118))) (.seq (.seq (.w4 175153218229573674 180782816440030074 96900318560295563 66960041475901294) (.w4 13167787814224249 125612054671070294 96900275526599031 66924509146188162)) (.seq (.w4 98168227256406958 291120865688495306 67630451335698954 121810136642422870) (.seq (.w4 59605330709120970 108160069128095382 190214002024582142 110981974478624018) (.w4 334889442829732442 177268888964373254 329820539588513274 328454379277194098))))))))
def a13 : List (Nat × Nat) := [(2276,4868335430790561297650380385615936),(2242,6074231088141715897991586063204748182341142488276573069652016734474043406),(460,557138005005259771189549736075),(2037,23295302988810454615220591030668833569999865036896),(2431,57449944083270229957795559645994589803607495721721701872483779620599761199132),(2436,4787205801444374250321725659160715),(93,130682719559082063515911595014925529972743),(2333,808895084958508407959487397387224955814998700748539637123280175431744)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 180646962329494645 320391269803297554 82128195110610039 140811737615895254) (.w4 181344181720915882 191335890448221950 98167187809437370 58760437623359574)) (.seq (.w4 70581991506642590 68196313300142034 104501427090557494 212587788062492706) (.w4 77901242909918926 189931032457188454 152214691150106314 177545686815282282))) (.seq (.seq (.w4 177404957888418834 328420994650284946 118116229839000494 116182432593942958) (.w4 89440467054168010 238765751152610306 137157133059954794 3307715387916698)) (.seq (.w4 177403450245710098 73257051819414454 189785738021508194 177263477278969482) (.w4 140809925430650087 180779174414062510 198089786586211403 124202025584891018)))) (.seq (.seq (.seq (.w4 12882086573965722 9640619193598310 326864420992910246 56930090015721558) (.w4 633733198709878 41729947469152266 232576218009372466 152211534448890626)) (.seq (.w4 183738402670838910 328415509800490082 177545755531616214 73257051819413058) (.w4 212589330000585886 180782816700204750 319976457361755754 70442636999304311))) (.seq (.seq (.w4 125891764520163138 209524806363580450 265503726456998701 179617425418429694) (.w4 61012894565469026 124909874648523918 63126508118676498 146439347478373519)) (.seq (.w4 128001722777667514 212587818308019830 102388324582753998 149116722754425842) (.seq (.w4 346465157137372078 127018514645846293 329538557720693419 44547248336214506) (.w4 212270266552226902 236509373004710438 286475626490567238 51587829387300654)))))) (.seq (.seq (.seq (.seq (.w4 128427603454006038 61297663843175930 179654528529270734 149112728433005490) (.w4 56648103179817902 224978034315690578 170227212857974382 282531867553108702)) (.seq (.w4 144335668205260942 124909930565668542 116464305984739226 300161797612572378) (.w4 144045259832626981 5840672367911538 211121267217142 183176101021811078))) (.seq (.seq (.w4 128428367777305690 205161944224566778 195140471151597817 171217447728648986) (.w4 51722030036488958 212589385807365734 106749825430492871 170929684718494038)) (.seq (.w4 212589385929532326 179654528529271802 152213213784380338 47781775622316967) (.seq (.w4 70375229555738 13265916243415798 14433029599200842 330103036901007678) (.w4 247066067531794030 184305540129293770 177263511761261682 179654528529271802))))) (.seq (.seq (.seq (.w4 31596290001146802 321131683410414830 278169928536100853 12455480348184694) (.w4 14425826850701542 106755318645727550 224972880246940838 48489371330741706)) (.seq (.w4 279293728213369078 774814275929242 21463126251733010 171071642136937042) (.w4 31599120520254178 177268025792332450 270855784005176898 102388324617750478))) (.seq (.seq (.w4 346430681428595698 300161067371269658 7813862039030745 125476037187012538) (.w4 73257704654184342 74802492734606831 247913391647428498 47076816673247010)) (.seq (.w4 17382254529937602 217851479392494 174027116514449990 173887774851928926) (.seq (.w4 279300553040532246 71418902283846 31597324973056670 139967454537908898) (.w4 212587895483474258 107877430217612818 59041908556893706 175434693208509278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104499820752610934 40041029029765459 13448867601384918 184163724455777018) (.w4 128428372101239894 32868691195401082 229050831400371315 349346200785457886)) (.seq (.w4 72093433660886 40044460461589074 151930196773110694 346434486739603374) (.w4 104501427117298606 128570183278987298 346462438346265830 247913271196978669))) (.seq (.seq (.w4 38914166839382206 774058339668726 13440857499566086 184163724455777018) (.w4 73258507866805334 285806951844616090 46233997986829669 281128748832718854)) (.seq (.w4 6975187055779506 146868311632445850 81841742276794654 38773442395704862) (.w4 57209795459482198 186554556928689742 192745241081877682 285772660732793602)))) (.seq (.seq (.seq (.w4 133208996996645798 144752804028813510 129412087267659906 100419288263629606) (.w4 59041521778494458 68337823961910110 39486913676773254 347418846054127426)) (.seq (.w4 188239493847911566 99714888070008390 177405013751565930 73257051819413058) (.w4 212589329955759262 340664868114210322 330532455322461062 216386927099321478))) (.seq (.seq (.w4 58759686012603502 64257119592187686 125329845142358358 61296529923707830) (.w4 189790299205438291 190775479012460887 107596341809190938 216389774653458062)) (.seq (.w4 177686458659572494 175434624487068590 57635929273045947 133772449454295834) (.seq (.w4 496616638844630 334607259331404662 340798617748964406 277185019587660918) (.w4 70585070998193822 94509868479743954 183597665182490814 125893602615430846)))))) (.seq (.seq (.seq (.seq (.w4 101966180839918490 190773606262182794 175153265511306534 319445766980178862) (.w4 149260728585756409 340806039456518038 70440906125936946 92965935342625246)) (.seq (.w4 212586211788525050 175994151302792910 217093389204001678 177545751234679774) (.w4 45111976534415598 48101033232768406 142781066325075437 341540118132625414))) (.seq (.seq (.w4 58762451983344933 247355101573483618 23714995102878290 152212788672531998) (.w4 125895286289925130 125187866418547610 190494012437369742 177264211836999706)) (.seq (.w4 111650435658879926 212756618514030 172479051211415802 173319589396415806) (.seq (.w4 57633360958268170 4856815889457931 152212779988753182 57635929523033202) (.w4 48066441567734554 127164960139841550 112248547311822118 59322670337821482))))) (.seq (.seq (.seq (.w4 294918290984732630 341504049107896886 212587818128581494 177684190809497106) (.w4 329828700026374178 129132020881493478 129554675741693230 320394237494368282)) (.seq (.w4 319972098182943662 57641447485839598 111538542012466314 92959660352152030) (.w4 73257051819413014 62984048439789262 98167354457166766 70583881292515798))) (.seq (.seq (.w4 132508135713604254 31036694272742950 297308496095153718 177269288444830682) (.w4 175994099714821626 21326924407053718 353581070483470 152212814447182898)) (.seq (.w4 151760619802006634 147289347177914830 143763784658128710 319972089562338670) (.seq (.w4 131246840245358138 151930639184765538 35682285679742894 94796110924549726) (.w4 308464553536720442 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1488,4564054729962791601975007804366987),(280,4766911013347134771270444628811915),(2339,319902813743449488014358836512451829268619),(682,1064706116050856754067145048206),(1457,51228148778482417317850310941916479967583983204287079572537690966140016941564107491065873),(284,6681631951917358417772494157206686006323338467020291569498886165514895367),(132,90675782637479742759346181),(2333,4868360204703399473871050557161536),(724,329433212765982962345472521214324305436811),(597,145079400379498799744417888),(1262,22107821758108822898150990205871372033072158564448),(341,148707174052606756505026732),(2269,21925033691919963061615067271768552608713931227194),(2426,92569926979381396465431419396010599017163472201276675640407842832),(2191,168697718293415986639559147207021446425161019143003502666465074030872624521866383616661302432623112615873167044716163801563711774220662914612896769601256394403001495560083261104476629914945394491263562162190)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80301137482949181 59322670314884086 70441266913150598 305052472578477154) (.w4 92964659733012638 177682949704846842 62983846509742114 129552798827615114)) (.seq (.w4 177264211836999706 127866861089133494 171067793794339938 308462500523086054) (.w4 327958865637736973 44126534936627858 129128881216097930 177545751238219802))) (.seq (.seq (.w4 108300492260874478 93246426588448726 89167208429587914 139967789427134246) (.w4 127157044453253694 341500625747771534 54396265515524726 492591952102402)) (.seq (.w4 171074876069315634 183881661198570206 175433121202771042 101966181023946650) (.w4 340658279645516730 175994151302800542 217091529425752974 177268644239709150)))) (.seq (.seq (.seq (.w4 224556427444429942 172481330725364598 53982299384780614 337277393132782702) (.w4 209665251875823362 137012422499962405 53551054674789242 199081907088728314)) (.seq (.w4 208924803648128510 129414518057927934 120544551533221474 85078455376087938) (.w4 32863962368255446 150379816691893886 70441266913153206 289154479288683618))) (.seq (.seq (.w4 126877682656025462 212589329954704962 104499820799788750 129132020881493478) (.w4 175153265511304802 133077042787324854 340665113079384914 177259014890923166)) (.seq (.w4 85120773634597766 130822485774638653 104788554125214830 311663170225769106) (.seq (.w4 125893602751620606 212589330000579482 31596925614886486 42293099392705163) (.w4 143201272736450158 83813651958926930 222444343035239038 65515441970816470)))))) (.seq (.seq (.seq (.seq (.w4 123639676723463830 104782803259428266 311949236522519186 128428372220252990) (.w4 212587788107582970 73259285142248978 190493565804415898 175153265511306538)) (.seq (.w4 177263159612478390 88742310690785022 251990913244008246 291119422578170022) (.w4 177545755459656202 124207686191222338 150210969825906866 16824342568045842))) (.seq (.seq (.w4 107034117760291834 127728154988323070 270851531967630018 150380851839174350) (.w4 5421681397142446 249994033759191530 107035337537557498 16823569448633522)) (.seq (.w4 97323871151659286 297169764392046566 270851531967632478 93242376366130894) (.w4 107744312109240498 99964400684040346 244250480243707502 71006717677798)))) (.seq (.seq (.seq (.w4 212587165293551362 144608493107349198 297212155807600326 152174925300830389) (.w4 71006717674002 82403171722926114 123787689848800490 100559931283541226)) (.seq (.w4 70159448329356934 150385846836070358 85080224811786890 319403878122721182) (.w4 217093389203869282 177545751238217302 61294988125343298 328417781862959954))) (.seq (.seq (.w4 329828700026374178 175994151302800262 297453325869884306 132790104779199594) (.w4 341323743081861246 76633394390701346 123927770314869107 238762525548676062)) (.seq (.w4 132084729331389502 44553901345538718 175158226119493066 128707716720039834) (.seq (.w4 199498235467336474 177684135037439082 101966232585961610 188100878185730990) (.w4 74385374112322278 70023688919391238 58478421589169034 328417781994952710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 320390762767389562 329828700046298010 18482218456519606 124486743139099762) (.w4 52003848541769154 85082436867660418 297452562164158426 128428367765901310)) (.seq (.w4 171072024275917038 74384957533917954 23724752182547382 175158226302116978) (.w4 222444342868121498 128708339434591154 199498235467336474 100138642287823978))) (.seq (.seq (.w4 252412833638978490 58478563432534922 125895037308049414 101966232368384034) (.w4 329828700234914030 183878173841363886 23723343445599122 341503945884503766)) (.seq (.w4 212589385843282150 93246289117907794 216385672970442278 175439301750236022) (.w4 320394263154593274 341545096141808518 122941482667808793 177262867460983442)))) (.seq (.seq (.seq (.w4 173327735920628662 23723760953271806 133071588194455730 93246314833585642) (.w4 123506146370852390 59041513211497842 216389774828439166 177260788745315190)) (.seq (.w4 73257051819413058 212587788107584370 328417781792442062 319976745348965266) (.w4 70442637259875191 125895101709748862 77197061483071522 58760429159884267))) (.seq (.seq (.w4 177264327908071450 83531575664120758 178246595447137791 107596341950748122) (.w4 192882512404875486 83530055447156742 177545751189719634 175151680534416282)) (.seq (.w4 58760428221600634 20308588764275914 77621129602991338 493232116665874) (.seq (.w4 277188305321395254 129128730974821782 175153222524539870 224548533245514618) (.w4 171071612017120354 200450808611148006 128010536300250370 126738104772529074)))))) (.seq (.seq (.seq (.seq (.w4 201053984193058342 307160678701926278 294919459154759686 59041513167980542) (.w4 178250632693876350 124909874709337006 73259285142247322 183739643986906010)) (.seq (.w4 183878173701903070 88597244749583307 23575683348629150 199499433571061278) (.w4 128001692823912978 132232725389182186 183735026695607214 277183640809964126))) (.seq (.seq (.w4 328244863252239458 128003573972143534 145314362556487050 125893602608878438) (.w4 127160317394095642 52003822822170162 493919133566182 126739329054868534)) (.seq (.w4 217093397793675830 177686497314935774 175433091115714594 266496289037161330) (.seq (.w4 152213033352628118 101974058060420202 320390763005024494 183601818474849746) (.w4 139966333740287235 342208612569253122 101974057907719730 340664868362983662))))) (.seq (.seq (.seq (.w4 142744375473153182 23859168337267174 297598496554159646 297630215015962522) (.w4 297593690570037505 59604110968817654 93246426563938246 177260243255758282)) (.seq (.w4 68336183417833506 183878173709373014 224549774672209406 340664868114211958) (.w4 18613910743753886 322923543590405354 277183640809964126 61295116874882454))) (.seq (.seq (.w4 152212814360028670 101974057907721322 340664868362983662 328244863390917790) (.w4 130957343281053790 248339379318989939 106047714097173794 225256309618186266)) (.seq (.w4 231312080253557330 69884905493565438 177545755573687846 224548898298727930) (.seq (.w4 118434137716754242 57633386730426030 278986905542397986 139963533139182502) (.w4 45389599089428358 330531485520826402 10019206929438 0))))))))
def a15 : List (Nat × Nat) := [(1489,856081984517695267055186437943740316280323168639749062230576174719004),(1303,554137947971370684720939913275684560479063457988748792558971458452914171983421771174694232071),(2111,304640011713755556461313731448076375441300930854469779424847165200254222179326188798788017518300954353678),(585,694218070344143253396933502439623035043912),(604,89727575447334617835838536653705625640),(2210,25613517662652612499385140866678475710676818661830053189435488),(2269,326708460960092082016531009807465203695680),(2426,329432215662394915997132574565783479492747),(2431,22107821758106496728846237975280605205274089840736),(1677,21742089493289300075010073503649882611766455746570),(1266,96273316649343992008102308496090053033771580384639329387166629946),(2114,184309367187255149716175992382798144023444733284133538678519881745),(2294,2676395714345698615919806946657640422847348800),(2332,8348363526703702783238696185078406309948576512165890898668100560085115171803406838664036484840945947031082575625271411158760006448110038362593986757362935806461122580469391365)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212587895483737201 104499820799788750 178247931151061222 107596865880005466) (.w4 71993828860431466 192882529644776818 101968345469096826 36421234832385534)) (.seq (.w4 199504471515139977 36385071114291802 73257704702283438 319414173130360526) (.w4 70019883618739666 224556517674911358 320394246223504262 217094810783220747))) (.seq (.seq (.w4 188104047779717726 222437449595817490 175151646271804338 224548533245514618) (.w4 65378174857581286 45391870890674118 132122726829459046 182334862961745545)) (.seq (.w4 176416509863464610 45389598821387946 127157040425799386 44553901462980042) (.w4 177545751193526530 73259285283147290 183738394151422874 127865619687346946)))) (.seq (.seq (.seq (.w4 107599155163894730 60871495798425214 59043145311651838 23615566455313770) (.w4 176420263658988745 93245872633223194 125895101600173514 70018771078154274)) (.seq (.w4 82971352952146930 45428378223052430 45393249527860949 30329844664342766) (.w4 147142038383296514 286475063957988430 199499257423007218 67771236185741490))) (.seq (.seq (.w4 297453318187720414 128705152530064934 253267197315844890 121108377597445386) (.w4 107597222255855614 59041371442580254 216389774828439166 171212594279424986)) (.seq (.w4 183738402564412158 177545755531613282 175434624438963778 101966180969680350) (.seq (.w4 342206392017425338 320398914756223862 178288978289436114 15131047416632881) (.w4 128708803366817966 107033417814057426 107596346344282290 58478236801370058)))))) (.seq (.seq (.seq (.seq (.w4 123360164607493766 123922264139828638 175431514882642102 190634741393196950) (.w4 224552007924389914 310859216946499003 41448515578172990 123647390430331882)) (.seq (.w4 124908362793026802 217337640715491226 71719560217854 128428548195033342) (.w4 129131058768842206 59323920161244806 116323268691167186 150385846836201118))) (.seq (.seq (.w4 319968550302323630 129974121167292310 20899656624574026 3729549883932830) (.w4 128432027203608322 23722532650421146 58761842155523782 70440923344209866)) (.seq (.w4 59605876222921446 177263455995365334 68337815261743138 56647476068717278) (.w4 52426086671783970 183174486378349802 133068019058282050 129136410339250190)))) (.seq (.seq (.seq (.w4 140670321719022679 123780809371096150 70581987211937406 148552192227875974) (.w4 129556062956751006 217093397793674538 177545755533182870 124909874755210818)) (.seq (.w4 104499820799788750 144610881112834722 224556410417910730 329828700227445878) (.w4 170753532247610286 47780383758680594 311803907637323210 128709026622145982))) (.seq (.seq (.w4 253260161899111050 44552415476256894 107597222311955894 59043965602827038) (.w4 192888246173501054 144608493102241798 319414173201403590 125893602656850862)) (.seq (.w4 61297663890232178 328417781862959954 340658279645520786 96872325160576158) (.seq (.w4 204566541504157026 80293015822075446 97884170869736722 151086300360803990) (.w4 111538997220148870 341508339778134494 144751343677152118 73257051819414454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171212761721149338 62984323317830538 353581283349422 183595994450166834) (.w4 247386931673109246 127159372423175729 100560360983700658 294918290984732310)) (.seq (.w4 177544338304209026 73257051819413058 177261978411402958 341538571943349734) (.w4 314479625163966065 336015291340227494 91412733269183478 58759149118884582))) (.seq (.seq (.w4 70581991592101534 150944746809009274 58196461346301418 37647288872666706) (.w4 129134778344735794 177682949704848250 104499820940171502 183738394139895250)) (.seq (.w4 183878173702820606 62984323317698730 319413494595658642 44404071549672311) (.w4 297309535468454402 143314360456123490 182329296689105266 128709044005051166)))) (.seq (.seq (.seq (.w4 330529720289272458 286474003138285762 222441688600219666 121108377838230534) (.w4 74382818565229674 58478228211304390 247352739476347738 177545755483116426)) (.seq (.w4 175434624438963778 73259285142247322 224549774498794394 183742856621007990) (.w4 183878173702820582 319972089584619690 77623928792261522 297313766156210306))) (.seq (.seq (.w4 178951657139935258 124909874755212214 183738394041845454 177263447337406694) (.w4 30752612270908907 32870615252144974 31600790966567186 183738394109609418)) (.seq (.w4 150801097273936615 83818144377671658 106329189077292322 195281075693229450) (.seq (.w4 140815092060461314 126738590277765862 222437732853293006 175151680534416890) (.w4 130963085651284858 183737328977249154 150102142847489946 275639934296755786)))))) (.seq (.seq (.seq (.seq (.w4 331370713625067614 151091406982285190 100003479621539858 294925493815152770) (.w4 71990689297665462 116041673441216194 70019956426214506 246362757979899714)) (.seq (.w4 130966654854305130 125893602656850866 61297663890232178 133211221809763258) (.w4 152212818655120210 342207620449637482 58029474026297582 32871800687498750))) (.seq (.seq (.w4 225221212023358602 278032953543560102 56930090054783106 351850230122654) (.w4 37789164581624374 70021511281841446 328558291800760006 178951657139936390)) (.seq (.w4 342207809404077322 152212814348491638 150102134286914666 177265719369343862) (.seq (.w4 329820539588514742 212587788107584370 319977076042565326 92966398149239926) (.w4 104501427141286514 99292168656324642 70442636999303627 124908362949399986))))) (.seq (.seq (.seq (.w4 80402254945388238 99996405784316934 172342118020779586 278458137028694822) (.w4 44969151833510986 131102594834174782 7955856930603942 151228364851058942)) (.seq (.w4 29633730326763754 18929954801915818 8234313476539234 56090844809330874) (.w4 304211620907646978 171917703527335046 51722030017091398 212587788066293350))) (.seq (.seq (.w4 226383278855495186 152213213791719558 346885630292169847 260300850223318029) (.w4 337282641622768871 313211394372834731 31314110703141258 212030090785654362)) (.seq (.w4 310402210835014082 32863782053420334 47647583395841134 48942833871291414) (.seq (.w4 295479411263997521 48911527838946382 47647583532025086 225391089780065302) (.w4 32867364093498114 204704435650106486 5819 0))))))))
def a16 : List (Nat × Nat) := [(322,189339183915053948903023670531690361689859413351948384),(2208,4036916759648097862495167286823136348950839330),(1407,19285598464177738772463873371323543743698045534143231759441951),(2269,4868335440160216123096063994822720),(2162,2810223328227624498796450880587644898129453195),(1388,37388695775605620517086154529700954251),(571,321263112362498808729275597242625506246700),(820,14020097521898996195413),(2464,5172616155800020784133890796544142),(1849,4103794495911835331029308868624186763291230280),(1386,345748155015781576664635579144271491751941),(1454,526850231406768490301172202163097355492053565533411881269158814532497379816307510766962429274144172829704095008829965546128058581018)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80435441320400569 195417840197767078 144892081165502610 179233733562931490) (.w4 128428367757517258 127017818868485626 328412799733404538 209489677804441158)) (.seq (.w4 340664868354591494 70270100888036510 68335891160698162 177546541514039754) (.w4 188378998785247266 150666389949817291 304349360710815766 328420676597913410))) (.seq (.seq (.w4 329828068733952914 292106357875254738 100841414802081442 111151350689762074) (.w4 319865067389526913 99999515415486769 59322670354074150 212872600176101334)) (.seq (.w4 128428372095607682 99152663728425882 103940494728333878 58902579606652558) (.w4 192077240515631010 47647583544745233 59779637632369686 80683267596685)))) (.seq (.seq (.seq (.w4 128145634287093410 91412776365400394 22871201217840798 234261657626019798) (.w4 61859986740154102 177261673513420502 73257051821773746 99153522748362310)) (.seq (.w4 280280436839583167 328696808564131058 149255170890990862 131241489730307726) (.w4 186837144215553674 123783064278077370 73257782011827118 129833436297236038))) (.seq (.seq (.w4 103098952868335039 58476548883680250 124486249180235406 58900419262877122) (.w4 186837144215552930 177405013708574714 128565931240394234 311487369704707310)) (.seq (.w4 213323851048093258 48634846060550293 151789875904971258 125755455004676054) (.seq (.w4 254813965272157670 103096655060866074 107878456751229758 104640124385429454) (.w4 131241489725984342 266352192905348730 128428372095603902 31596925612656674)))))) (.seq (.seq (.seq (.seq (.w4 101685861244665970 129834174953362670 58761189425579643 69879717119201050) (.w4 58341081419550442 128428367739027570 128565931240394234 99153522748364014)) (.seq (.w4 283664420287840371 145315883004790030 131241489725984342 212866449739022426) (.w4 141515936268492178 128428372095602418 20868652487609926 3176633215025154))) (.seq (.seq (.w4 213292128353849050 131241489730309022 177405013831260066 44549168292892226) (.w4 264524429987906434 108017832700742466 116464422797778070 61858444920426218)) (.seq (.w4 123778743531538134 128428367756462850 128565931240394234 123817651618518254) (.seq (.w4 298997492169641721 134619313970941410 69884020851547174 78324108361144834) (.w4 59041521786096634 176982865668148246 123785031415698334 104501427117429678))))) (.seq (.seq (.seq (.w4 101688584270186530 72014905708170 171775364038729746 31603531443933990) (.w4 328702696991166482 192039367351013506 104640124471677118 124486270649962070)) (.seq (.w4 212867248703475138 145739371009087314 130960010464661446 128428376390701998) (.w4 188521789172812698 192040093308325311 104502999075200402 142112704846825506))) (.seq (.seq (.w4 235526340789603733 135187748626958938 142079886990970646 142111914494596014) (.w4 264375468671573289 208794382829421582 280278710241396042 328696834329215626)) (.seq (.w4 151647708193031438 59044012918378450 123923148921441878 266352192905350802) (.seq (.w4 128428372095603902 101688588565153826 123958320425012842 782442163018117) (.w4 191192558704066566 134616118431908346 125047146164194950 45535237046082058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59606477498027414 70583799730472598 32725256454604754 134760292177747286) (.w4 123924750993133290 73257051821773742 142077520420080458 124208960757796286)) (.seq (.w4 188523275289563330 307725522684382991 176701317678042146 135604905995473942) (.w4 73259280955280830 298864046350767338 78381037192610 45529593503752062))) (.seq (.seq (.w4 183318591125888799 51581533192126822 57635847885755158 79280774515721138) (.w4 43281156506454370 212560119535974 51447792082026498 340238167512909030)) (.seq (.w4 259594366774607962 128987937590543718 232853449512393026 189367721744468962) (.w4 79872864825839166 57635147625465638 33288129201770702 107601667672704270)))) (.seq (.seq (.seq (.w4 69599285922564938 228210379381737182 125751181473288242 125895092980096006) (.w4 179235210871637958 188240168266175410 84655550315074798 244533415669730794)) (.seq (.w4 59042466810891242 66539400902674058 203335896002006733 56514474661447221) (.w4 57070522586668663 304065051100911582 47641463231415734 23292151215095810))) (.seq (.seq (.w4 66502412646815378 125751580901052014 144891132135016378 128566884743056962) (.w4 70018865536765438 148832700792900382 59042840445655382 57637750469232266)) (.seq (.w4 33288129201770702 107601667672704270 179516080387196542 73256965978395878) (.seq (.w4 145879004611154918 295446637559877054 200061863927289358 21041734178768546) (.w4 774058449896962 22589043431505926 191195827329368698 3172720444902370)))))) (.seq (.seq (.seq (.seq (.w4 44544113276814678 33285805523668502 221737889491781222 107597222312483990) (.w4 145880426131426078 179516136170524858 177405013698483218 73257051821773750)) (.seq (.w4 101688588620729926 252414770739187135 98447657729330006 177407706621610782) (.w4 102145585947938298 199498467179431897 265786713280550770 144326296651113842))) (.seq (.seq (.w4 129128731070504706 128566884743056962 129833363164305306 177263301190946442) (.w4 127158230074695043 76628714655406 209638025918087442 99998390086469054)) (.seq (.w4 64671021328965822 265788229380146830 143908516450730930 125893602656719790) (.seq (.w4 175433202755767194 102109009966208922 130961977528093446 23293070138183675) (.w4 279303877320572930 128428367755813762 212589329932160582 129834110523999950))))) (.seq (.seq (.seq (.w4 171211798571353702 145593642551419246 59041521975895446 116462030570457950) (.w4 125893602656719790 175433202755767194 129832203664035294 188239493881596758)) (.seq (.w4 57670963411354866 216107058652717465 31596109468605038 319834465789083650) (.w4 175435032463347286 21012336268875674 236369236626703878 286475789806666158))) (.seq (.seq (.w4 212732090389306246 73257704661780210 227191983746651374 221459953683596766) (.w4 44547411550995966 224661732390404746 224729072339587866 275359491171356901)) (.seq (.w4 3173450403349074 32722430279358366 70301667800584338 102529062060885806) (.seq (.w4 22877106962238302 143905441254150206 104501427117298606 175435032463345698) (.w4 102109009966208922 134056710 0 0))))))))
def a17 : List (Nat × Nat) := [(2162,329433212765982962950378233951348375920779),(2276,594279227391425926459239759936),(789,175868431823794325773766281386467847136140504265719836),(2272,4766923396072147456532011879211148),(1287,22107832908479262147657285483995462452259037184058),(1364,2698710071836111118794185797527441166986002570),(424,212282141204899604438721780089317632281769775118083502691230015522),(1991,3855443100302870787217568142889843803702769148731922899154270355775749713715546808334),(1949,211460091753239414724320935333193499427450261879546847228959514658),(879,21925033675586243661023637081699550993470125047839),(725,329432381815916676566459852336312941256843),(2215,702364075508330551164732849729583649759260),(1596,85405718266398120785561391401013731370),(1022,57450413469433609296515315424810916478376484679791518134693469341787473117215)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188239493923147197 179656929559875579 58761021778763242 257489837173183370) (.w4 188238626325337010 99292168656325450 179654408310791319 177408604473722842)) (.seq (.w4 175435023821901306 249853987682191054 290553238405062246 61296529950182942) (.w4 290593138727783174 216672220291072593 148690120684150850 145738086706512818))) (.seq (.seq (.w4 212587899778437114 101685865531248234 123788381561492710 288584305385967611) (.w4 175432382446117774 213544007744292558 100560098766427162 70441249723319934)) (.seq (.w4 125893602555139622 99292168587643802 275494855515474819 125756051989925470) (.w4 100422286324468506 59042526823909326 179658836421838470 128001692836498306)))) (.seq (.seq (.seq (.w4 224687402326235150 104501427071685554 175433125497866274 33288378160453530) (.w4 145180479690572282 101685865531249582 22874447153042662 146160312057266682)) (.seq (.w4 102112905578488978 99293401323869102 48064902868995518 100419619122256902) (.w4 108862532504455118 177543457727518350 73257051819413058 61296529950184682))) (.seq (.seq (.w4 111643129825659654 100000816828452462 100560360751435158 70441266903189150) (.w4 145881392583221438 61294206373270546 298442496363793854 125892872415290258)) (.seq (.w4 177545751378732498 280957277756919362 288161560349179910 49047871655314842) (.seq (.w4 95355358657191914 149676825055659366 129691904200870498 74243601517317582) (.w4 210480419397504566 83675886672611538 130256464795864598 138701122072021838)))))) (.seq (.seq (.seq (.seq (.w4 329821686352122894 58479933339928798 59041908369201558 224551221996364902) (.w4 130961646885998342 181772230984668102 13019229395527123 7389128606679406)) (.seq (.w4 280990944634011650 8800098390189290 281270439633813558 130256464898887906) (.w4 183879131453131598 212449889532448362 224556667852228526 135326226964222898))) (.seq (.seq (.w4 40888473087577738 132897857871483030 126171594517453006 247496938623538098) (.w4 129835845724346606 178108701164116466 215229456195982270 212447879524195862)) (.seq (.w4 340659499550973950 101827547982926894 138701354007990206 329821686368375726) (.w4 75652641969513350 127018080840518130 106610598501518870 210897009714465562)))) (.seq (.seq (.seq (.w4 89585121785220586 245942259254370834 83670797136369502 128428376390569494) (.w4 129835845693148790 100137160461978746 322506913716079810 130956574396057086)) (.seq (.w4 173886391952643947 183879135654649502 1900224752950943 33849013369773882) (.w4 183881944524718398 126740590668120982 8801408161752270 281271315804003438))) (.seq (.seq (.w4 280146408150998118 172334263617526214 101827492207464026 183879135787028414) (.w4 100136615115557966 129837366071200754 149398257821489390 177263099408352150)) (.seq (.w4 40603832984310563 336863762167693314 14292807203100970 148411562097443070) (.seq (.w4 270999940394851350 144468017652240550 128426954908572494 183877855810621046) (.w4 110834618453528422 230459421847790750 63546345471544938 233704604595326322))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177262996403720342 285038995631707058 127160377338953822 124064736893410326) (.w4 114922555349999070 129833715509167742 329821411490862002 183736920790997230)) (.seq (.w4 319972089416323222 260584520057923027 233980131105769802 152066858517601174) (.w4 128428376441691930 183877855924915830 248512651214655638 128151325114566197))) (.seq (.seq (.w4 313916288555621982 177544870784469134 126879078560894530 313955561799615926) (.w4 314059555762671297 11471842907595514 351845886264542 37929906345410574)) (.seq (.w4 169945707816361670 186975472203272418 216952359518274834 241160852699943078) (.w4 101827547936917834 82828571235390562 248477466843352638 177546236457585862)))) (.seq (.seq (.seq (.w4 224552660759416406 177263099591069446 331618143590098078 313955763785368070) (.w4 126173209455562545 55947156777929710 149957041573135798 177263099405864514)) (.seq (.w4 128144401637417862 126741274618959446 56935304283622942 37788030656119390) (.w4 297316403226936374 32300608932090622 179799724304568330 101827547936920514))) (.seq (.seq (.w4 183738393964782750 129132106746106006 115056184605084562 224552660772652678) (.w4 319972098042171142 83676641519969746 6967371392130523 35677337835079202)) (.seq (.w4 23999652421108874 228069676306864774 126739311733580746 309274635970219470) (.seq (.w4 251575882163490938 174167952725973402 1910236350582302 78328617939305366) (.w4 58904447997380238 36944228527441406 8796503214195710 76070515441762)))))) (.seq (.seq (.seq (.seq (.w4 280142611545391110 130256464846724914 141796896033147726 178951562726151274) (.w4 115055424377785942 224552660772652678 319972098042171142 53138242720599690)) (.seq (.w4 82264972563514858 148413619334743246 14292335050429566 43840077715541698) (.w4 72252092776994 37509592221417482 277185547810309170 169804966033032846))) (.seq (.seq (.w4 108861694973380022 149961512765821154 234827858921329686 126877399214136794) (.w4 329821411490860610 138702397691072026 82827192440655358 196545797385555142)) (.seq (.w4 319972098042171142 73404369207862115 100001791836753410 108862249039629094) (.seq (.w4 128430124479222806 141803084868685430 115056077282939030 224552660772652678) (.w4 319972098042171142 125193286816013995 217093994800025066 127019502563693486))))) (.seq (.seq (.seq (.w4 231273989166668014 177408965063018898 14576098159858614 102815553631620802) (.w4 149677860352101322 252555375107049086 95353125242735630 201186741590887994)) (.seq (.w4 232996630895465722 149957041787835354 127025648591375990 63405419094023034) (.w4 118574901010041138 130961651195774598 56938018656555838 229054142836441098))) (.seq (.seq (.w4 198234093302910482 277183640809964126 129136225661555454 128427285429818834) (.w4 318704451194651886 24284069500754838 319972089416328658 120158296735649067)) (.seq (.w4 318000884092308606 144468017533100762 128430540911616866 138701354014024862) (.seq (.w4 193163996031422038 177262996403721682 248517616329757622 149959786199191673) (.w4 128007993529670186 56930090054788046 24312403261063494 0))))))))
def a18 : List (Nat × Nat) := [(1829,347128228173153118883093609906365483016288),(2272,4908925023911883600037883264868491),(2340,5132048863735580610862172744163467),(2343,72543850941356738020442176),(636,39282629204423547127882186678129770839485917241486),(1498,702368727867192745600794014779728512409629),(1959,699656771138399450182922114929497993396253),(1714,1336457348677919090356663350737638680859320116341610111005),(2420,21468314412557046670794995988566014882946518351903),(2230,993160384755186784372009878612628117794625424004340752388),(454,13252640427792078448965889142758369894108284464071515136365599427530055685),(1910,7849891752438625222989975450394786),(853,1262775917984490936956068782255),(1765,20554664013087208885248065910026905543684347396127),(172,35820561522889103387110353826697870867997630755941316109446773602233713535706935337176405147025383429)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 37651004019507889 277184285089793066 171072316334874402 124065862120444950) (.w4 248476607787638238 340661088606161810 329822279072551862 183738393958750446)) (.seq (.w4 319972089416323222 28078625769956819 250728308850885990 330807995511150638) (.w4 71921406379518 149682894028996614 131241502615741714 77341673208220858))) (.seq (.seq (.w4 101827547936917834 129835742651158042 114914596739288186 49055403862888074) (.w4 250586012385480802 215690296343597178 71401734084226 126181348259864346)) (.seq (.w4 246229008470576590 101827492148352046 107597239550021146 152073498511609482) (.w4 144467089808888846 327849780939784990 129837366071204338 329823717893019886)))) (.seq (.seq (.seq (.w4 141797578797031226 110100291856307118 330807458689517730 71401734084946) (.w4 141796938986626842 333938872083092398 126179574351730565 131244277275496026)) (.seq (.w4 32299311815664914 58618957074993162 281270512819049750 101827547936919778) (.w4 140530614984314814 110834201779447250 230459421840975006 59042745844174442))) (.seq (.seq (.w4 224551221996364902 319972093747203846 149675802913571615 131241502697784826) (.w4 83669800675384274 130256464795602454 110834201732123470 77761458890410206)) (.seq (.w4 201192316492612855 10629560990895618 144468017720262962 54395389330916598) (.seq (.w4 148407692280531610 281687292272247970 171071642103649102 329819160964960994) (.w4 183738393964776986 180646962403282790 82968711707428478 233704604595324926)))))) (.seq (.seq (.seq (.seq (.w4 177262996403720342 244356322374652850 324614231904032762 69177052101282470) (.w4 327849780977534974 177405013709232366 115901228020697087 81563707544373914)) (.seq (.w4 109432204195992614 241439119163858022 187397676100164630 104365057561008078) (.w4 82966946287390882 100138070998846850 58478228208159342 110837904087655526))) (.seq (.seq (.w4 177405116783332474 329821411490862006 149396973709364762 319972089604411290) (.w4 90144953388402403 254242734498189382 126175687372769946 215684567046886122)) (.seq (.w4 127158882799265126 177968053948848082 178951691555640326 152070852742154234) (.w4 32300900729029202 180395685345296438 114493797333669873 130256464795605918)))) (.seq (.seq (.seq (.w4 152070367404034894 148409783953558711 131244668193934982 32299311727578294) (.w4 59043785233861514 58906844589004070 217096979650512382 232436545511036094)) (.seq (.w4 128430042933694690 149398455396010830 104922978112443358 196545797385555378) (.w4 177545751197587694 308291400833928842 194750720215422366 136867441527554733))) (.seq (.seq (.w4 132930408257493126 124350979227158547 194712533589888658 24419691551589442) (.w4 343047642898825218 147564414069441578 95493308832485498 169804970328002106)) (.seq (.w4 152076771342615990 186833072527971526 111401927804918470 130256464748677450) (.seq (.w4 141796896033147726 129130878427534434 71850776427957138 193163996023688182) (.w4 177545751197586898 131241201010189190 190498324464346330 308145286954030370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152073949568374810 141799872257921974 183879135787028230 32303250159505558) (.w4 232468556036769006 229054130034775897 236932212392138242 126171173570552786)) (.seq (.w4 317153087566580378 171075490472464506 144468017533098446 329822223286344758) (.w4 138702402024967706 129132106756070266 63412634603293606 193163995993671674))) (.seq (.seq (.w4 177262996403721682 180392167930532790 132933634011238521 323066170904873626) (.w4 239611284225598482 180359663570587078 58760094065298422 129129826169195430)) (.seq (.w4 340659379146659282 101827492148089778 183596183379715230 319972089416323222) (.w4 64531860074571219 144468898165234458 14288761370906306 128431752370130434)))) (.seq (.seq (.seq (.w4 11471370168896590 171212461055213578 183737118398681318 138700757129692262) (.w4 127163808158159790 83109895733969814 72129747396265206 149957956620978166)) (.seq (.w4 325175888906750618 39622132242386842 183595929862349854 77901629495381862) (.w4 232574504332369302 224552080935293966 44826550211251974 129835639478747146))) (.seq (.seq (.w4 141798631034524418 244149767574852710 144471560958188973 115342474366752606) (.w4 58759711810456638 124068997405281278 34277028174826390 633668757161210)) (.seq (.w4 178948989940727818 110837869761467214 180640528504261754 130256464795866034) (.seq (.w4 135323422442326862 171212499800233062 177263425862570214 132933281657423099) (.w4 322503805017719702 266487643353718782 11471370168897382 171212461055213578)))))) (.seq (.seq (.seq (.seq (.w4 177263193934336230 95496395787310182 82971473287644926 77618509441861414) (.w4 129131174810555754 177548474250634270 183736920790994458 152212818649091942)) (.seq (.w4 219203140615902314 63970568023376814 56938156077681434 37506551384179014) (.w4 152211826466161714 149958149689381994 132898064162821038 291260082602844602))) (.seq (.seq (.w4 74387676277186246 58478958395329318 108584433493935758 217088823524002838) (.w4 241160852589450262 79313776047491134 77197912079665362 177544213551187666)) (.seq (.w4 183596183291891266 152212814352158566 340656458814133354 101830425610490006) (.w4 196792883876144286 100278005314425726 115056429395806958 127019558352525842)))) (.seq (.seq (.seq (.w4 59324482846498903 146580810796304246 193729518787956530 23436797007560902) (.w4 55806917431334270 12740799344876554 125187900829403798 130257955167476246)) (.seq (.w4 127158689520881178 131102788113601826 84796996417850882 48629305582358598) (.w4 149678229464485858 124350399289039658 73824434185637522 73961057052985070))) (.seq (.seq (.w4 58478228247090782 82826535267665542 135323070163387138 126034417405596530) (.w4 77622134468445078 190771772239842846 131102788113601826 136870345077064451)) (.seq (.w4 131242275595559058 295620801775079522 234965057301973654 101827547982403034) (.seq (.w4 295658279542793094 84798513672685997 48629305736368198 33144050068817294) (.w4 56369931917266490 224265903034140214 4472420428087422 0))))))))
def a19 : List (Nat × Nat) := [(2420,306288361744392050582886724317386688233536),(318,22016489056145914561767602560610547679059690192960),(2311,1483630802148153128758229338699017671817131828514323497024),(1557,20554664013087209108369432270832893036234187210783),(2069,328071418623441708729471913980104986149003),(192,14356035497341716855319853181396095687243633365055341165193614731960202123838285267919122094796265021911159005189),(2100,240798672476185577853077310675269184775466123280509252484326571032256072260486078977220014817800504991773),(31,9049166990049396107927502953842313227476801877329875721976740490625194457150912319556339201631601094560931090543288088928268)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 249739761864871617 114914828680890094 58759686002251358 295621621955627318) (.w4 130256546272969474 170086440966754054 130960792193667302 127158689532674966)) (.seq (.w4 190353274893044494 178954341608396070 319972098042172274 121952200188860654) (.w4 104782726106516914 291261688971595942 178950755335345446 319969787350029230))) (.seq (.seq (.w4 127158689566628078 84798174371284907 48629305793646662 253542495870717442) (.w4 107313973540622494 107596590951761690 189929245844901326 323486901598622994)) (.seq (.w4 69038341730148018 174590195259477594 26388891118281678 54395389342187754) (.w4 71019465343362 37789160232648714 128428372188660790 169946120099925622)))) (.seq (.seq (.seq (.w4 183878173702689510 325316059425607306 329821411578676474 144477522392582302) (.w4 177263425820498006 39161309184992134 40609605314217546 34834111100289282)) (.seq (.w4 144468017525362262 171070649905780822 325318700971659494 177263426008581370) (.w4 319976745126533358 68612440008071255 178949518270335586 180924666336971798))) (.seq (.seq (.w4 79312740915154486 77197912079801810 177262738574477010 101827547936920502) (.w4 343295794356360050 178810829664882206 99581585066369846 321660990807280530)) (.seq (.w4 148410050209057434 61436322771174638 325321393875781374 128428376390700682) (.seq (.w4 183596183379708750 183878173706489702 340656458676244630 5111663141528734) (.w4 132930438267863134 61155796825871834 98448924684257602 37932285815750670)))))) (.seq (.seq (.seq (.seq (.w4 214562760185153158 178951657169033242 127019558352524214 270854641597618414) (.w4 183878173702689502 107846791102664854 130258431997183630 126174423659941318)) (.seq (.w4 59321201594272766 104923317294927994 140534553333277678 219205263358631714) (.w4 124063388244315734 325319276423220314 175152449424655610 128428376354661842))) (.seq (.seq (.w4 135325947981138766 177263425862571106 75648901052998534 77337674467056794) (.w4 130256417443481930 79871907033058842 51018182490164418 49047403411865986)) (.seq (.w4 128145986427224874 81982084608231502 13972055938502170 51721420180489150) (.w4 130957197143638950 126460494371589630 16646068204540846 279159768165716818)))) (.seq (.seq (.seq (.w4 33996489377780558 352988368274946 5559304736276486 915680790773914) (.w4 126456513868402658 1766440730167458 183596380858687290 129834329646109798)) (.seq (.w4 40889650002329694 148407975964088903 126452644097098114 285069089214235810) (.w4 40891462514186694 124345747957289118 126173385373326870 141796994777946086))) (.seq (.seq (.w4 3310713360421990 173461379041529538 247492386167524862 327849780939785998) (.w4 129837366071204338 149398257821489390 177268931934234066 9641425484620678)) (.seq (.w4 77766058831577986 81984163373977106 127019558457514530 278275572998410174) (.seq (.w4 131245977990529966 206258131552111806 244254277087728774 15976078016186706) (.w4 70375215137258 41729930203955210 171214239294751874 152072038204510974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79450721180914894 130256391619154754 183596380857371470 110834201782457446) (.w4 180646532899480734 58479933569702778 63545507996572054 149399975987709582)) (.seq (.w4 177405013709232366 224410427441259398 95776428785861758 235386793045986874) (.w4 130256043948316510 177263193881381710 110834201782326370 245376444474100779))) (.seq (.seq (.w4 105346586526422930 129690894963904094 14713362031775218 83956652888365406) (.w4 42714315296673310 19070576117744106 70375191937450 41729930203955210)) (.seq (.w4 171214239267361614 169804966032249598 187115131554566858 140528596446155982) (.w4 107597316765714190 132928342365506418 233704566100272230 130257959447367274)))) (.seq (.seq (.seq (.w4 141796896033147726 104501427123328102 149399696740001234 327892928269061894) (.w4 128005274765952957 73122778279256934 129975075805531626 114637820586173014)) (.seq (.w4 63406235092458478 193163996023687474 58478563275248566 190493999597427094) (.w4 71586656491542 125892872479121178 268883380406396370 59041766821530446))) (.seq (.seq (.w4 193307581142206090 224556667980287574 135323654332552290 50288122025677742) (.w4 245806619950256926 147564122022158906 183596380858419862 136837279159096422)) (.seq (.w4 126173385255878682 16543927632105154 20759399096746450 65236001653883466) (.seq (.w4 5139733689472650 20618503768313926 196965982757657366 127019502462112542) (.w4 5564738040829302 280982401996752294 141801568650461778 149678375597051478)))))) (.seq (.seq (.seq (.seq (.w4 51721934442828718 31596113752949670 124346824808435834 211276180688530) (.w4 177262807348092722 146578555849708319 222437728740511286 172198886276273114)) (.seq (.w4 101827547845035930 70018895566409210 135325947888600702 20904157934982066) (.w4 352778137174018 132926611735650194 280982401949044746 129132544965541986))) (.seq (.seq (.w4 141798631063884898 254497242538774678 318849457990077346 132931851432034354) (.w4 316311385660131666 3448238366330890 152075439660274878 329821411549585202)) (.seq (.w4 183879135787028414 63406179453833366 193163996016871730 177262996403721682) (.seq (.w4 126040426246509494 136867420291375903 107040457061240322 8234313493449710) (.w4 70375354074706 37507689643573258 277185547897209906 170086475265156054))))) (.seq (.seq (.seq (.w4 148408929201230554 223706814170074134 268604856126608406 61857525849201170) (.w4 329821411490860610 129129834750218174 193163996023688182 177545751197586898)) (.seq (.w4 36240991009612678 43981588245584518 332073928674574338 149965232071312658) (.w4 249741063488216046 58904447997380238 216946943543411686 128427599098352830))) (.seq (.seq (.w4 141803084868685430 82825946900141162 196545797385555142 144470878105308934) (.w4 340665095984973534 319972089496277142 309274537237185763 131242284413294434)) (.seq (.w4 249742338906589362 58904447997380238 101827547991316502 115055424377785994) (.seq (.w4 177546236457586098 135325947857012634 84796988036977582 128142494748840034) (.w4 80970638 0 0 0))))))))
def a20 : List (Nat × Nat) := [(766,344405969359502357158649634617725755211910),(2420,37388716033250982737168776394177052736),(2329,2620643849189092611181029119619166414941257792),(2265,24848036940717982579072376560372534781539002728460),(116,113643749955240298975371273),(146,742816011993373809945319079948),(2247,20554664013087208885203496139197853707824532029471),(439,99564777831771283731491247092624860421552551021469622060158812191),(312,168383807595211778477537027296904467203522057405194244),(1787,704070412721929665624872217181948697859279162198633652999909545705543348131463213),(617,2685116284922173974462317979897462583171127540651311603743)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45675742470806537 149960361743418506 130256550782242254 126740247049113226) (.w4 12883113153469346 40884341416336182 84798808949753106 128001722901662218)) (.seq (.w4 252559850391536558 179936016475293282 14431423074209586 40885634165050882) (.w4 319972089425366666 149959227780801111 59042157559489110 326586863032798230))) (.seq (.seq (.w4 251573979358500090 54396265515524726 305893109222277506 37790105125453834) (.w4 297316403226936374 169242011783598846 128424845896910050 183738394139888462)) (.seq (.w4 247497269338508794 82827952696266902 123359975614122418 224552660772652678) (.w4 319972098042171142 87372448952951910 53837546174093285 128006009258706878)))) (.seq (.seq (.seq (.w4 239892278313418790 39900725070209894 774221561660354 51449686231941122) (.w4 101827547936916754 125895290584638622 196543843242675098 18226859965618414)) (.seq (.w4 183882112030016486 70302432162156694 152072557791872654 35158952489979654) (.w4 9508776323514525 148411592335360898 104789044042468322 1760290338446870))) (.seq (.seq (.w4 177404245046002182 183877855810621046 107738488285760410 196545797385555378) (.w4 327853397351012590 83672845729604382 132926658761527266 149402909226371422)) (.seq (.w4 224371298380485550 240594694195446702 56935286967047910 149956289927775430) (.seq (.w4 120119461343985666 184719110995248170 297316244433080442 18230686778594046) (.w4 144471088526590046 83671011738323242 316312794412158494 141796896033148534)))))) (.seq (.seq (.seq (.seq (.w4 149398455435072610 193163996031422038 177262996403721682 316352694875001782) (.w4 253365587299868109 78322540680251894 210333978151291786 58906844629637622)) (.seq (.w4 130257955158169622 82825946897124890 177546236457585862 71396232608155534) (.w4 243935432635782346 50884103247696678 3026927855665158 183737118347042618))) (.seq (.seq (.w4 196543843259847786 149678375588534510 234644671173956526 125186174147166626) (.w4 37795774482284554 297316403226936374 143060522351923966 268882852083994634)) (.seq (.w4 49049194561739258 149960361629519970 270993828548775506 200909870750568082) (.w4 326725281178390210 107744200405878798 193163995983448950 177409609381252694)))) (.seq (.seq (.seq (.w4 329821411490862006 104501427123197026 149399696740001234 247531822418169606) (.w4 129693476214476769 210480281867846086 114912161389811662 173882951460521118)) (.seq (.w4 177403566283889046 141796895820811894 183879135781129990 235631010231028826) (.w4 278032952424761922 183738393964777638 214417139293133355 112527471079790346))) (.seq (.seq (.w4 177403605055114562 111256092075037622 104925927782190534 148414929447489434) (.w4 56930090054781506 122093312349110278 37650566039670194 58759703181591602)) (.seq (.w4 193165525026021062 196545423838482006 170227212857967774 124065862120444634) (.seq (.w4 247491445369150942 329821411490862006 183596183302641902 319972089426285670) (.w4 250727173998880210 147566754880228966 3313736926563870 140530438846881686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 72552406550651410 84098919367642626 121248634118150998 83249602461633590) (.w4 58758075370635510 100275471191180958 178948989940730670 110837869675219738)) (.seq (.w4 129833376096782502 128428376390702094 127025648591375990 183597463196864446) (.w4 270854641523954790 170086441148417742 100738468806857474 32020546786234437))) (.seq (.seq (.w4 91269895568035382 291258042601114718 77620721460389334 143027259066224762) (.w4 91272141779573010 32863215133203126 281687476895288890 124346147388982410)) (.seq (.w4 101827547939544598 183597463202893338 171071612111098982 91309057087050498) (.w4 126175335262000437 296604649837756618 147564504490907882 120123356967800998)))) (.seq (.seq (.seq (.w4 83390717916023070 58760905772439134 249742184330104002 127018690770837650) (.w4 183738393958748094 177263395746811390 80997178883941254 91416590097912826)) (.seq (.w4 59604119739238086 70581991512147606 14427720840185810 3314282677866566) (.w4 132930923705074574 127158895640117818 148416157660943966 293090228560790766))) (.seq (.seq (.w4 40182290528799266 21322144000835870 351850168779214 37929906345541646) (.w4 277188305321268518 99573858420202902 128428376392142422 183738394139888462)) (.seq (.w4 124909866099478010 171071612017116878 100703284434768642 149403240088014474) (.seq (.w4 16297217195447214 290139774736735933 147566166519120146 128149568710579354) (.w4 56928543875737078 351863143727490 190489463985869810 182330722772129070)))))) (.seq (.seq (.seq (.seq (.w4 126035839088663958 135324981361314102 177263193902751558 171071642094605414) (.w4 90253673056506086 144470942560620086 40190145746903670 19212005055464970)) (.seq (.w4 37929906310938634 141796938933805558 130960044815356846 19247932563328510) (.w4 92255062192230469 44408787251167786 314344887694986810 19071263312517450))) (.seq (.seq (.w4 130960560144842914 194113841956195890 92257896852292966 147571792876866054) (.w4 26670933276819654 54395049994683082 127862376908784162 170089520474033690)) (.seq (.w4 177263043580990206 277182502678594083 317863324778301018 184577802379264934) (.w4 132930734610391078 104501435610105882 141801615933115902 171071642094605414)))) (.seq (.seq (.seq (.w4 149394237777318118 221417486162269102 256216503960143206 196825906671847358) (.w4 78763375788546 341925638747003914 129974470018011146 190775478922578786)) (.seq (.w4 84097755517883378 177405361518086174 127018690769130422 61296521362869754) (.w4 107596955976403166 82971352952147138 105632343502948894 59043072420548094))) (.seq (.seq (.w4 100701802544436586 149681171608184274 149964390257724878 141803084895165974) (.w4 171071642094605414 149398455494447334 264908896232215470 244255922019569210)) (.seq (.w4 171212761782359102 167830973291469599 165019831296791226 165723492966011546) (.seq (.w4 166990100297355906 45670670188614254 164879007906601758 164175294693970506) (.w4 163471585776702002 162204914020848158 161677114078728698 0))))))))
def a21 : List (Nat × Nat) := [(617,11872223771733694537228463269666339886182576960811350774838688841352708104),(680,2942744668613054545350098667107095220728768765227271667742),(507,125132013405146208512565278),(656,10304097980428428630295069100056700),(1758,37388716033250982737087711600884383808),(715,188590895087890894887548847995692655898589513510355008),(115,2509131956419633392950226927600450835409535007),(1340,23477879163887038203639660491133108422095367831583),(1148,2266894509802733265366125540627004039939363368450732924327893560907751087958414389525830725310461161291108570601481183778142442431098848544931845)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182471065098326497 159390078351905242 158264144084144554 157419689088192906) (.w4 156434509489312118 155167824848163154 154323374147440950 153056698096488730)) (.seq (.w4 176279092343935242 99994086550475110 144471088591738614 83952430908640426) (.w4 188662483721193822 168538272800117394 164034698964177598 149681875898933062))) (.seq (.seq (.w4 124346147519929382 161218712190918166 167417307749355126 276623860687507922) (.w4 270852485524165730 153197409813992166 171071392872600286 152212818637296562)) (.seq (.w4 246364819674567786 100136992910938994 82971352952147170 192882529642548154) (.w4 130959306089759182 177263426008587130 318386440183948166 15834283863775966)))) (.seq (.seq (.seq (.w4 130674760086126602 240872376682086562 107456338744517478 141796127048143794) (.w4 169950281894532014 6160548759802626 318841392021047229 144470873650299482)) (.seq (.w4 136867420291367075 319972089404655642 146579578057033755 72974515987745342) (.w4 198793001709673142 26670933051777882 352103581417970 177263193826590882))) (.seq (.seq (.w4 61299441940631034 170227182792024966 328096351855514370 9641482286992954) (.w4 131099051452865566 143059757850632250 127158895640121026 129974470195351562)) (.seq (.w4 217095854514836774 123500202130351082 107597316786818418 246362757979899846) (.seq (.w4 126030917092447594 329821411490862006 183596183302639130 169945862373184614) (.w4 183878173702820582 340662643386026798 224556427444162710 95528484676731343)))))) (.seq (.seq (.seq (.seq (.w4 144469387690057813 129129684457562370 183598906345198558 183878173706490982) (.w4 196796689084256406 65238450926979218 69882951242550838 93945557056948158)) (.seq (.w4 58478228211304390 177410099026007402 127025648591377334 175150993388670726) (.w4 62984585268759342 72553089520699270 340656961037471642 319972089496279930))) (.seq (.seq (.w4 222437591150143023 70019767412393922 129133249132693314 83672845888062338) (.w4 67768014916625966 100698169117837326 224556728092003978 125895290584633094)) (.seq (.w4 152217989681712026 177263425862572922 121952320477438854 232577506566933282) (.w4 177405013751434002 183878173706490806 99995778718669267 107880745968015314)))) (.seq (.seq (.seq (.w4 149818451641440722 247492218416728878 135323654478695322 101827547936920494) (.w4 149434881179591838 233701632589764021 98590572865459118 187675689345390999)) (.seq (.w4 99996487453182102 99436754446258402 135466431933254546 102247771790186902) (.w4 58478215323388706 115760091067779822 112382266934496454 130256464795734958))) (.seq (.seq (.w4 124629898677259086 190495811042904410 136420207751796002 40891836145410866) (.w4 169383174435050414 37928768184981958 248935035472649926 248898682751484477)) (.seq (.w4 240875808446025270 99997900506598382 128428372095601842 104219913415495286) (.seq (.w4 232151681963336582 277183640809964126 126176761215652606 316733730236368938) (.w4 248899881234271902 128428367673623990 232151673373267046 277183640809963686))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20168242101293822 248898506751804310 112525349398449774 81701979680083570) (.w4 319972089375168086 169946236016463386 37928768164008678 129131286437502662)) (.seq (.w4 128319649245893730 317013685853687953 147428156368947846 132789993099565878) (.w4 127019502563430242 169804948864960858 5847690473706206 38351216867737614))) (.seq (.seq (.w4 171074876068921346 314482175411590242 184723594912406214 138000587272293470) (.w4 315049940924436254 126173402550444850 101827547936920494 187397572903379846)) (.seq (.w4 77453451006682 37928768149586986 49470380355946066 171074876069052422) (.w4 128323007913070818 245095905953252557 137997142589505942 130114859679815170)))) (.seq (.seq (.seq (.w4 81703839448370706 94513128508167766 127018690769130414 169945699241625946) (.w4 126596709213769954 220897162410007430 177545751195222422 127025347943665270)) (.seq (.w4 5845792097896794 277183640809964214 112558764295525118 252557436731461329) (.w4 315050451933528466 169944436511804542 56928664295772898 171074876069183498))) (.seq (.seq (.w4 124626312381797474 7638443941366606 287741950451712802 314486922359806014) (.w4 112523640011039150 340659087152452526 56935398746690266 70620034957322)) (.seq (.w4 37647284623574058 129413723486887622 124626303791467490 222861783749824022) (.seq (.w4 84241151483645022 133780601399970943 133810086376574846 295095875162808537) (.w4 295065217747848877 170086441008567398 8234296267833670 277183627924669506)))))) (.seq (.seq (.seq (.seq (.w4 137964587846800126 49194415950995714 94794405778101950 45672749085036090) (.w4 179797868837406134 129411318313456638 101828982455864290 104221571349155466)) (.seq (.w4 319970483047835090 21321907943183566 56929471533876446 212615948730378) (.w4 152072076958827566 194397571898216022 237357732025536130 7251380358811150))) (.seq (.seq (.w4 273105367520976570 220897166809440514 128428376342988842 183879135710875254) (.w4 169945699183175122 37928768166887590 37506542829895914 277183632219766994)) (.seq (.w4 131804860641252094 198194314524955566 139967338560161006 94513128508167766) (.seq (.w4 276731828645202266 14574664435957966 169805391246462754 76459801306272482) (.w4 109426354399152326 129693755426151542 139966831877884698 128992649159581954))))) (.seq (.seq (.seq (.w4 106754876200915958 137715654615305186 211756926963262 37507689550905346) (.w4 62279403144152118 59041161182120478 108863760969439686 231167030662205666)) (.seq (.w4 173469350568465430 98730700410391802 63404581485873886 193170348450973318) (.w4 178953190499879826 101827492148089774 124629868767415834 149395414725103222))) (.seq (.seq (.w4 183738394041853086 318560273599339939 74519955964222 81707030578530942) (.w4 210337470136913426 127019433747484310 190773765175186538 8796198366287142)) (.seq (.w4 78676343754466 1910159059784534 257061130736438802 176980275993581230) (.seq (.w4 183878177963447210 89304995413917751 102847057314520574 71436080060641) (.w4 135743062209273066 296754982264048490 242588662 0))))))))
def a22 : List (Nat × Nat) := [(678,2698696457384213493215742442653187403857092638),(1652,191585055301586474033298583050265518587996775589494863),(1061,4564052250152707853635206947340352),(1637,89400034918644905138206882099792592975),(1588,2687559699236561836153574028404433403205533768),(2420,18300323175131137024176),(2252,796704083311072197720325552862030265260943481285087471207320819890267314771451909),(950,23203624572206937071430505080434767689016081113093),(2096,108564581406647821055965259568885816114679596518043659519765995602113835728904),(968,386142436390964131771602558676465530433439849724911621),(1896,20554808986986811881871039846144655774213625937984),(450,796739590587575452213478467738592311007810731805402113021623879321484287063351307),(13,55706911553118654921062493892723705387359612467798740250071577922199076479605057117077508),(730,7650185196658479144221517183334266195998371671937817053572980949498518148463778144390),(1850,2354942538950896616087072078623252046665437491107711408590791390740406459848686772084091240334475028336389520971488827937000325565312885850878130006322796840377324857650072055524390452826838929596420)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40885818798316777 136031640969217754 31746545269280498 177399662179851294) (.w4 130960208180087630 190634741392805610 120967416821647586 60449751390422662)) (.seq (.w4 58480182458779450 115336182146731202 134052726097120766 63830062485800714) (.w4 340658623266359618 179093803516104150 224554808259449782 149402909223491794))) (.seq (.seq (.w4 63447187649400386 11198352012285665 94505225704771330 126736601764661906) (.w4 210337470136910230 3448336959213206 134056333986041342 83392775266438890)) (.seq (.w4 340658623266359062 177264332092676122 152352134416634806 224554808259449962) (.w4 319976745170835666 134478525174548235 239927582878925374 67063240826098897)))) (.seq (.seq (.seq (.w4 202735579657342686 239891015466158874 175293934197604946 239927642907415458) (.w4 80502728237169 266778034801154722 134338023713476146 95071134935224554)) (.seq (.w4 239927642911737878 99998128070921505 78746024274888290 239891174453739782) (.w4 86068926386870702 128004755127733778 234964198446141210 256504155275073018))) (.seq (.seq (.w4 134195417880929606 128428372072400650 176983003103562574 190773765136782242) (.w4 62141418819491106 98308681205090478 76915101195634358 115759588583737354)) (.seq (.w4 292385651839143222 340658601754561302 196545367997356058 84238239566336942) (.seq (.w4 149399666693311958 81664863872689310 315046161356491390 127019433747489582) (.w4 330420284554286178 66784024899167113 178673605493327122 290278755853209178)))))) (.seq (.seq (.seq (.seq (.w4 134618145949159194 339535425041664710 176980499135269502 177262966254670762) (.w4 58760678262248742 83388948364463302 123078152752532206 84241782856025726)) (.seq (.w4 319976745170832854 129273551940587006 290271071928787186 8946518035077574) (.w4 135186086654837638 130261498451795082 190492290160070282 58761593013998890))) (.seq (.seq (.w4 58480182458780870 175295167050878146 224552080937260002 329822863184562522) (.w4 190667958651921286 316880069404331777 131383738940197138 128426804575147306)) (.seq (.w4 190773756592983578 98447820949886246 175295167050878170 177267012172059618) (.w4 84238239566338258 319976745170832854 20900132392240906 242427408240674030)))) (.seq (.seq (.seq (.w4 43251676965180126 45670377975776466 183733407674466898 134449277361656542) (.w4 173888655160321510 188105735921403118 177544243786491094 170227341669502490)) (.seq (.w4 183736890720853830 131383666071901282 24567089701295022 266772034789376926) (.w4 126736734898818810 275919997125723894 256500113617914566 134195417880929606))) (.seq (.seq (.w4 63407459196276222 83389309117598146 108721984031229622 115056429395806958) (.w4 190775474586330578 176840745199933466 196545303576384374 177264469539495330)) (.seq (.w4 84235190183334838 319976745170835666 223989199762529699 23436758346828570) (.seq (.w4 255791370962408962 201188107293757454 101827492147956350 104220347190808022) (.w4 179831966623272646 215117596746514669 179796675005326046 129130564851279190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177263103692702102 152072046794183386 21323200537072631 127720754778276566) (.w4 146723244808539666 204286604093886062 94513390579031234 124625616793834414)) (.seq (.w4 73539978536358626 51722030137515447 267616867475194110 179938374413125218) (.w4 247912352200461218 62279403223844906 171208956377500190 180922682094324750))) (.seq (.seq (.w4 109849121114363930 58760244370148062 104222005093666718 298301260731190870) (.w4 135464164145829346 128428376390573474 124629868767415118 149395414725103222)) (.seq (.w4 340628052880336030 193168823514500294 120369872061010862 334613748852002438) (.w4 73681368939435402 190494012435400726 134193300686017831 128433191195578098)))) (.seq (.seq (.seq (.w4 217093187304754922 177263507478746082 335345435306038198 339817449656618333) (.w4 306319269033745510 83388909711332646 121811300773464810 62138648481566062)) (.seq (.w4 268044942595787994 135888670091316314 135465830630624994 128428376390570210) (.w4 84235190183332686 88035788593141970 145173693641327498 273103447767318726))) (.seq (.seq (.w4 141234263787509626 177266647004811130 240841222215502170 179938451673124118) (.w4 111256693337427122 295905119904141406 177405013876610938 84235190069038710)) (.seq (.w4 280422626129679066 352194058718786 71539130434610 171070357986542634) (.seq (.w4 6976102902566067 273106733470259910 139404637825076314 177262356367085410) (.w4 84241151483645558 183738690343736026 492759485317122 37788026413843510)))))) (.seq (.seq (.seq (.seq (.w4 277183632219768190 114389996604952150 114353412126871445 177262717090205506) (.w4 319970599194660310 352193795653634 171070357986542642 128010586631017570)) (.seq (.w4 94509477727245998 254985063850515534 149079894421998973 128004454487892734) (.w4 128431516011668430 352193795653634 322540359729218610 322504183220475389))) (.seq (.seq (.w4 169381542392958682 56933921299567362 49470380355946102 171074876069052422) (.w4 247916611774420066 131804967971392602 179940659375574858 191054406885116834)) (.seq (.w4 58480152403840834 108579322312853134 351845868571670 82826999154021398) (.seq (.w4 188941231350678574 277191041092883658 129129826169196298 177267969949769130) (.w4 293370402005128118 84235361888966866 335312286710307054 319976745170836898))))) (.seq (.seq (.seq (.w4 222302596164658491 117733906791762578 290277402891848334 106758733120871550) (.w4 105485799273991138 292385132170512150 120967588627285630 78182722154073318)) (.seq (.w4 58761434105972454 104360243036759506 175294015808935962 128428376390570978) (.w4 130256348939619150 268076583643587462 52424738088093233 185991847378616718))) (.seq (.seq (.w4 32867883798303854 260861468298117374 130116401507011982 171213955889564694) (.w4 152070251446735894 150378442301576442 135464125494005610 335311127018411378)) (.seq (.w4 268043649938955690 177545751279771042 319969787305987650 149395414543177966) (.seq (.w4 223988296729601182 23437299512711274 129409853591459238 144612362840903186) (.w4 81982853289804370 219257378 0 0))))))))
def a23 : List (Nat × Nat) := [(962,42540184505253922660657759876478484614),(863,10304097980428945238216572315074684),(1588,37388715991157092171110105824981745728),(1672,1308935895195697918702618543728610316114490173006315950343332103169959476684405738973487841871780371746717837706137837573)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80537367157281 123078230078070582 108722830125893770 171071642182158562) (.w4 98447657718718434 187397676045764230 114915679100014718 196687260775812314)) (.seq (.w4 110837195421059850 177264379294977146 127018690770834354 104500155757828334) (.w4 99470160694675490 148971071889149741 305897335664478630 169804944522547346))) (.seq (.seq (.w4 43839906080035550 56928728539398158 183600512532807690 273066327461139198) (.w4 247913249722138822 145315857156083738 169800194441940654 37506543010387046)) (.seq (.w4 277183636514866770 169839604944278626 169804064207474569 169839604955944038) (.w4 37795031452812881 21005485933272366 55808592496231942 13586783469245502)))) (.seq (.seq (.seq (.w4 148552832086115202 128144375966142646 253400349789589106 59041521774173190) (.w4 171071642208766998 82826999215362766 152070805487948798 58763620311569658)) (.seq (.w4 135468935974030306 177261901251155314 101827547936920502 84235190183333402) (.w4 319969868906308766 179374488224860194 121816019689115222 233698110689838726))) (.seq (.seq (.w4 84235361937987422 253154952569199091 58196461374871037 37647288872666706) (.w4 183739875854582834 171212375274755170 151930669337481935 59043102484926382)) (.seq (.w4 97888444616739862 188944718926779386 135467986637096582 99438167589459314) (.seq (.w4 177545751238610518 124629898653798006 319969869096225114 99470779211122722) (.w4 98593209976952245 114913952445434714 130257959475154118 306182139201489755)))))) (.seq (.seq (.seq (.seq (.w4 98307680443768486 58760905783314606 217097971863588058 196547416696758398) (.w4 73256897178574994 177265689256332186 319969787305989046 84235190183333402)) (.seq (.w4 98558250157281430 210478684230978990 180675725833475086 189118368739957269) (.w4 176137465743219221 140389873324990682 189086637685805998 38351216990816602))) (.seq (.seq (.w4 171074876068921346 190810452793823462 297312155659472777 183597665076057390) (.w4 190808803474740142 130966762075399761 336298405983125562 31746832878214450)) (.seq (.w4 144612302747012918 73541159623135134 130256464748021806 175437441940527002) (.w4 83392732259754122 217097971864242926 178950823968707598 224552080935293870)))) (.seq (.seq (.seq (.w4 252562426356533594 138560612235937042 254633801029848982 344984635624982254) (.w4 144612302747009430 177264478087614366 315185639541149250 147431592299138954)) (.seq (.w4 72106066117698 277183636549468170 170089520512966038 70773597901566) (.w4 14290535451662950 133075316120944894 138841825217024126 152212814348486226))) (.seq (.seq (.w4 128144375864960590 107040276730547106 129130564845638958 267475571884755858) (.w4 94086964755895162 65094088506148486 115759588579546366 124628558731355602)) (.seq (.w4 175153213936175950 223568353170756534 129588601818122586 128431846722833177) (.seq (.w4 31464533267747719 150382436705309802 293089760253120378 115759588579546366) (.w4 100280827118423662 217097971863586438 177264327750521870 99578625797067634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 149395414635318162 129593807318485838 152214802811656341 183597664987841894) (.w4 148552965318316178 149012303463912366 144046213102116197 318000789626884122)) (.seq (.w4 145352252721926374 48626526708897941 150241746527520354 148975066118033510) (.w4 152176956700431278 145175269927625550 128144375946743986 129411318207944178))) (.seq (.seq (.w4 69883728820112950 68334838978120674 129554710041266210 175855458268810330) (.w4 100278460565492990 58760905778989002 293096215575465178 99577285875144730)) (.seq (.w4 177264327754714002 101827547982664626 84235190183338886 175434624628887702) (.w4 32303524015478994 352194029098874 183738016037536930 137854652748046335)))) (.seq (.seq (.seq (.w4 20626376449917126 137715843693743902 126173402742071294 212304423345393242) (.w4 82129724220578434 108016604300515886 351845942888770 41448983561176726)) (.seq (.w4 115056429448496290 112385307743556430 101827547982401130 175150374912200218) (.w4 127868274033364446 169946124356880542 183878173702820582 11474011770619043))) (.seq (.seq (.w4 37791853177014790 171070319331844866 81422377308562179 60591755866081970) (.w4 125749661041494534 32300608935237742 131804972269765758 315323925627339742)) (.seq (.w4 124908440238363566 183594937702354482 126176769827082982 23437617353888487) (.seq (.w4 252276790580941206 33148538392088998 160375245065228726 160938886509040074) (.w4 162064155056345570 159390168545825286 158827240066716182 158264354537284594)))))) (.seq (.seq (.seq (.seq (.w4 157701434648105578 157419985440805510 157138536233636510 156575607754658486) (.w4 168960120187196722 155871834439356982 3316167909639606 131664178961384686)) (.seq (.w4 170226731790438226 154745595202572602 153338181663265054 152915252031459582) (.w4 154466194775281922 178671668435947766 290980493370396250 73541133901175638))) (.seq (.seq (.w4 292528352306073090 121107282442395778 76635069306964510 59322846409984066) (.w4 340803977807333006 293375457263555946 171212130457158818 152634992452768510)) (.seq (.w4 183738402564673766 161220211177493602 167410349928813486 276627799105408470) (.seq (.w4 175155322796446042 77620721504162682 171495086116145790 71444669996802) (.w4 144608754982000518 129271233623565590 130817417587658438 308011507533287606))))) (.seq (.seq (.seq (.w4 108023785568672302 108723074939030954 98447657718712546 114915679144707718) (.w4 210478426533072090 129833376096783438 101827547936920502 212587788022648278)) (.seq (.w4 224552016510786394 156293217891846302 201754028455990190 315327971474081210) (.w4 211326545243083518 37226738567545874 774062633845706 11611205724602382))) (.seq (.seq (.w4 34411460548175326 2047159654482922 144615506808865686 286615840240769734) (.w4 189929172807388982 251009371490813994 102536196218754034 59324358267440498)) (.seq (.w4 340800120926701198 293375457263555946 94509993121094718 177545755531610270) (.seq (.w4 224549770201075266 175434624400166358 122622307486469598 110136449936329362) (.w4 58479791631175082 115056403748161158 3487 0))))))))
def a24 : List (Nat × Nat) := [(96,1416263396845279401113035982854389762903048254),(1798,84411170655673919391470160405427626108),(1203,23386858564818707822641360397736258256669633667077),(726,2854824818790859509631382171323453153209499786),(1588,4564052245014293396840725449605184),(1283,42540184507728291655745497978132357254),(1343,129968048873632234326057099),(434,990424876772970362494080131211),(1249,626159602915120454621819418288953033613451),(1271,4564084440824969642173556436041792),(2240,2709639205817887151549554147181193426093031262736527630341),(1110,1477494086298594443926236807186185992818707227545309020232),(871,24959325963922549928572595497216012359475485428215982729805930)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 110837195317646349 129833376096782502 175155322676907638 320111588844082042) (.w4 128428367766294674 291828873830109079 11188632506670790 183597463201585498)) (.seq (.w4 92542811127911166 137995463314449274 9643410847768834 184577428874923870) (.w4 40884341568643114 131664178943304110 267053668512370530 183738402564412162))) (.seq (.seq (.w4 246369239228552290 217093380505667806 98448555474752430 114922555378961442) (.w4 84236740658923134 202137553931540718 233418370752251466 317267386367812614)) (.seq (.w4 268176527767573358 324474924569666298 8938408941650822 128849764186132606) (.w4 222861783609708446 286615840129487806 73541129605946198 292529494819147266)))) (.seq (.seq (.seq (.w4 58479933525140946 99721463608186886 128428376390570330 124629898653798006) (.w4 124909874755209562 59042890838412938 286198635609530490 175151607573055522)) (.seq (.w4 775341721490298 314764617545487182 183881661304475878 129271233560384614) (.w4 238765403299973906 121811592830589782 115056416510903958 177262828886889486))) (.seq (.seq (.w4 124629898653798006 212589330000578906 11190359085064291 314804182821836670) (.w4 149113737674957569 289573015433847546 241157657230250206 182334162985621694)) (.seq (.w4 3313122916637526 133636870297948930 292814740764037350 121110211685717098) (.seq (.w4 139405071495531038 107879594878502542 293375457263555946 178956450376130658) (.w4 223566845502625690 224551221894777178 130256464795866030 224591611958332238)))))) (.seq (.seq (.seq (.seq (.w4 130820072028054929 210762027677322898 138703475910836630 128566803142741570) (.w4 104220050862836482 132930378290239394 129836713319929954 110411731613456210)) (.seq (.w4 58900440722769838 186836688809693082 177262996333860078 337284349828763274) (.w4 131245977990530494 127156463749140106 228073228301438466 33848489133671442))) (.seq (.seq (.w4 31605605621891226 130254656755404810 129130972865301326 148414383890959846) (.w4 140529897674446646 211180417589774086 186830813290498854 212868477061502190)) (.seq (.w4 135325505395561394 177545751210825966 248580654638507166 100420770049760142) (.w4 210057197611584402 177405013709230234 188527931205817270 118856323399129326)))) (.seq (.seq (.seq (.w4 210056403135432330 130257963741156326 19640268210148590 172479038331753230) (.w4 231025236596949242 36669269172754026 5841647330985494 11611205714509846)) (.seq (.w4 54852872027573898 54827626404849057 71444645872682 243828134635181958) (.w4 255794291480920122 62843280849440498 337709913632476646 127862892535551990))) (.seq (.seq (.w4 110834734306889282 112663385547149030 110270882375337702 98448417979827846) (.w4 134056432846703834 179375342883510178 101827702552201562 319972089496282270)) (.seq (.w4 79027963105551123 117308280928281426 107455578665589586 131100176684751914) (.seq (.w4 126877206069977618 73678319512657998 127021001507148718 112666108417742054) (.w4 80012644585116650 120967236417685222 76915582210607850 123078466269022302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108019177073215102 100282901591426710 101829996055824006 128425528778231414) (.w4 174170949451877122 30328931196839118 110131192892302574 136032147719789514)) (.seq (.w4 125047605703019434 129834329594469138 120967236441672782 59324147836323462) (.w4 31740278812380366 134197286229049598 177262304797205878 179375342883510178))) (.seq (.seq (.w4 319969787300743514 332633055903522363 260579567944148174 51730929250798650) (.w4 130960152198980114 134336958560539666 14288980392477574 116575728016232162)) (.seq (.w4 231309713666676358 319547291341495498 180782722058886370 95211417107369038) (.w4 35505016171990554 221873013367963670 181625712430088250 125189743487291014)))) (.seq (.seq (.seq (.w4 106471142028417790 188240314247481386 134197157376103658 80012700343674230) (.w4 115054689987528774 58480182469265730 115336182146731202 131382390432007046)) (.seq (.w4 98447859693331090 212869426325687514 84236860881703954 131102380009131478) (.w4 75513575005325970 92540441546524958 221594923061810806 131099876047522730))) (.seq (.seq (.w4 178675744204596230 127021001595489882 337422223686438538 74522941877979906) (.w4 58761593015437938 83388948364463302 58480182468348654 135182332753546434)) (.seq (.w4 177405121155638034 135322898325640170 177265719511026510 46233666245469062) (.seq (.w4 216722075492846 126742687473804526 128143061650580830 105069866000392722) (.w4 106752651360670986 128567571940182154 130961981903934694 134197294796312170)))))) (.seq (.seq (.seq (.seq (.w4 110271260340069750 83390473041022318 103375217899276382 210476433616342014) (.w4 315889417959181942 177405121155632866 135322898325640170 177265719511026510)) (.seq (.w4 171212375274627974 129415539096652402 52150392999185894 14285033343881994) (.w4 131378460444924650 269592161570586626 76916982480050050 94088175821984514))) (.seq (.seq (.w4 315889417959178494 129834256580021986 112663385547149030 177405121155634094) (.w4 58761219459716074 115759588562504902 130262310175840094 329822433650216406)) (.seq (.w4 174449431857242899 41871153198994254 30891893727101534 135038369576715114) (.seq (.w4 134906213523065478 189504606501538874 128003574011596382 135182465828200978) (.w4 191761023601544162 73263232470424734 103374981878582170 110271513728452702))))) (.seq (.seq (.seq (.w4 80011403255941922 58760905773223654 176982796948284790 115056429448500126) (.w4 99152943029098402 177405013751565930 188523610292031042 84236860821411050)) (.seq (.w4 101830425571429846 180816484929578142 915655040237713 257342876314698394) (.w4 125188472060843502 130260008078613182 107599361197805126 181942577936141506))) (.seq (.seq (.w4 20905704083620413 2885386947958403 1478819777417998 173178521110355723) (.w4 243687315593822222 172056825825400546 262828941305484059 281270504226627734)) (.seq (.w4 173601261898506830 130961483772531518 34410721779188118 96341027913765659) (.seq (.w4 188239669982463862 107600830087763182 202734080860392435 151188976665690518) (.w4 56088078903744698 1595 0 0))))))))
def a25 : List (Nat × Nat) := [(708,23386836420622840489522305634195306480271705366667),(2033,2698718238612876641642216348751868098870599776),(2236,296752146477107112640404988980159521726469),(1595,557135283815221348723686178880),(1620,1280730765465898971553199795840317106725830024502387440929785675997215),(961,4564017582693193406193028274126912),(1274,42540184468112396972985899547566030986),(2355,85736747369538452534032888165147181060),(1284,39050636351670705729836586199406936128),(1440,5753826393435461960686821132011920065390804996),(1986,25812680713543180487211980861268404003136259112709956936278028),(764,36913711215978575555430363857520172646150776442823621869145625161741245763489672979596150179126050828),(402,238358326665335059079485774848238446907114966856988885715987654918240451631549605985172725764),(398,3089796879925916005223851696983306676858634433520556556312)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 185993191545046585 37371431921850886 34412040343191722 173601261696909330) (.w4 198239350199747170 56651999623844578 14284917445299806 128004613567221454)) (.seq (.w4 178812427287203862 90150043054050926 65942314565175818 91130614054062526) (.seq (.w4 58759866442911014 140954652694218398 58900453554980478 182189018869995914) (.w4 210056403123115062 128428376390701998 112666112712445510 101827376097072106)))) (.seq (.seq (.w4 186867084353408650 289850908223936253 189507028932561890 90144858936905062) (.seq (.w4 94509125583703578 1342304141347331 184441724794896634 174451167164833594) (.w4 34129976963826706 11610857827140190 34411460827358686 71444645871658))) (.seq (.w4 2041129550419586 73543161038930923 11761955033648862 21462469122262058) (.seq (.w4 126735184337896018 134193631087888898 32308756430655126 178812427287203430) (.w4 222865434355502702 123500292197524914 82967530484075890 59041161015265070))))) (.seq (.seq (.seq (.w4 293372815758527502 177123607451078370 177261750828077990 130256464795866034) (.w4 179373367205629510 224550792398047578 130965997829950286 111400522214249490)) (.seq (.w4 58483455232643094 177265277005927914 188239498249442226 250132112667383022) (.seq (.w4 136061405115517866 17944581967515881 14285823705154538 336582174183883006) (.w4 37507191593571962 310678359879254030 169242050439485746 8940981644624874)))) (.seq (.seq (.w4 134619417088819606 177965953781931102 253261076864242642 115197330153216190) (.seq (.w4 31739625836316462 134056583247762454 186835426197573354 130256464795866030) (.w4 179373367205629510 224550792398047578 130965997829950286 234264147684987922))) (.seq (.w4 58759686012606586 94514567223118554 92012546937653814 115195766836631741) (.seq (.w4 180921363492964302 210056093866595310 125892872415283766 188523283921573054) (.w4 84236860821411050 101830425571429846 223109621672518814 197248209221782914)))))) (.seq (.seq (.seq (.seq (.w4 212906388793530274 127862892327149153 251148657386229299 79592467931407810) (.w4 126601545488894550 231871568442498250 177407023727970566 74523070726999622)) (.seq (.w4 115336182136507258 263111794764093294 204846599132876246 180927436643830406) (.seq (.w4 188380639354096658 179516076023157686 114913943909766374 111256959631956386) (.w4 217517311111894895 211041647061180838 112666112702351402 83390507420551514)))) (.seq (.seq (.w4 118997079106717790 263111094672230038 204846599132876246 180927436643830406) (.seq (.w4 188380639354096658 179516076023157686 114913943909766374 111256959631956386) (.w4 259173962684991531 340094384830483138 77338091046247734 124628459910008562))) (.seq (.w4 74522941870246234 98448873252654310 59324147825446106 58761219419081934) (.seq (.w4 130255653096721606 177546090541157466 121395052741370758 75789454830144194) (.w4 191620329118048694 188521742025167790 58761266600154346 75367469873958086))))) (.seq (.seq (.seq (.w4 115336182146730874 62841859148287594 115759588562505194 65129668029389218) (.w4 309833990834159937 14144330306230886 181629255968168898 94790819619211066)) (.seq (.w4 252697418195214834 8944636682241786 112666112712445666 83390679252928230) (.seq (.w4 115759588572071810 125048413165914934 242705717919815738 123084328838303374) (.w4 127864133593925246 188382606495650838 115054689964069814 59324147967135462)))) (.seq (.seq (.w4 111256959752146126 135884319310416790 124625616643626914 319972089452366670) (.seq (.w4 74522735901182023 230883360837404618 176701317678042202 84236860884850594) (.w4 177405013709229526 319976745126530678 171074922502920430 81848945011527226))) (.seq (.w4 144469572399072150 329263452223637198 180498927666136574 249602464641257094) (.seq (.w4 104648839079730754 128428372050774930 112664282999360334 63123793824781178) (.w4 149959799021572250 129835742640414230 3691 0)))))))
def a26 : List (Nat × Nat) := [(250,1819138337135372978779468667644278132455572845671775364547412569074769042546067673086199251214340),(653,23386457257584698822995639525326126442348343771200),(1512,328069590671256372279630287144809806135368),(908,133595638178369848693088403),(2273,557125914160395903040076972096),(922,866187440184401696671180146799756397574220571317003667310680109285440)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 45).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27d0406480b90161f863ca06e00d57151e2a345460a8715082a0c53f8a7814ee29cc5358a6414b229144f6899c132c25bc4a8092c1230240047408bb115622a8454088d110c220c440885110561c4c38507090dde1afc34806560b0815a029f053c0a70142c28484e909d012c82470313056c0aac00b0014 else 0x2850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e9) else (if page < 3 then 0x28d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca151429 else 0x2950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca351469)) else (if page < 6 then (if page < 5 then 0x29d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a9 else 0x2a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e9) else (if page < 7 then 0x2ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca951529 else 0x2b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab51569))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a9 else 0x2c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e9) else (if page < 11 then 0x2cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb151629 else 0x2d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb351669)) else (if page < 14 then (if page < 13 then 0x2dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a9 else 0x2e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e9) else (if page < 15 then 0x2ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb951729 else 0x2f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb51769)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a9 else 0x305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea) else (if page < 19 then 0x30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a else 0x315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b)) else (if page < 22 then (if page < 21 then 0x31d663a8c7498e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab else 0x325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec) else (if page < 23 then 0x32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca91951329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c else 0x335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad else 0x345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed) else (if page < 27 then 0x34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d else 0x35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d)) else (if page < 30 then (if page < 29 then 0x35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad else 0x365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8d9b1a36326c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed) else (if page < 31 then 0x36de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b37366c6cd4d9a1b3336646cc4d981b2f else 0x375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b70))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x37de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0 else 0x385e70b8e169c2c385670a8e149c28384e7098e129c2438467088e109c20383e7078e0e9c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e069c0c38167028e049c08380e7018e029c0438067008e009c0037fe6ff8dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf0) else (if page < 35 then 0x38de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7138e269c4c38967128e249c48388e7118e229c4438867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c30 else 0x396072bce571cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9439267248e489c90391e7238e469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c70)) else (if page < 38 then (if page < 37 then 0x39ec73d4e7a1cf339e473c4e779cee39da73b0e759cea39d273a0e739ce639c8738ce711ce039be7378e6e9cdc39b67364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cba397272dce5b1cb5396872cce591cb1 else 0x3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e831d053a08740ce811cff39fc73f4e7e1cfb39f473e4e7c1cf7) else (if page < 39 then 0x3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b else 0x3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe else 0x3c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c167828f049e083c0e7818f029e033c047804f001dff) else (if page < 43 then 0x3d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e43 else 0x3d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e83)) else (if page < 46 then (if page < 45 then 0x3e067c08f809f003dfe7bf8f7e9efc3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec3 else 0x3e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f04) else (if page < 47 then 0x3f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de4fbb9f763eea7dd0fb99f723ee07dbcfb71f6d3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f44 else 0x3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd19fa23f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f89)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x402c804d00920114020803d007200c401680250042007400c8015002200340028000fff9ffd3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff59fe93fce7f98ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca else 0x40ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404c8095012202340448085010201f403c807500e201b4034806500c2017) else (if page < 51 then 0x4132825d04b20954128824d04920914120823d047208d4118822d04520894110821d04320854108820d0412081410081fd03f207d40f881ed03d207940f081dd03b207540e881cd039207140e081bd037206d40d881ad034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca058 else 0x41be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c44186830906020bf417c82f505e20ba417282e105ba0b6416a82d1059a0b2416282b9056a0ac415682a9054a0a8414e8299052a0a44144828104fa09e413a827104da09a)) else (if page < 54 then (if page < 53 then 0x42448485090211f423c847508e211b4234846508c2117422c845508a211342248441087a10e421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e0 else 0x42cc85950b2216342c485850b0215f42bc85750ae215b42b485610aba15642aa85510a9a15242a285410a7a14e429a85310a5a1494290851d0a321454288850d0a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096212b425484a50942127424c84950922123) else (if page < 55 then 0x434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b42167 else 0x43f487e50fba1f643ea87d10f9a1f243e087b90f6a1ec43d687a90f4a1e643ca87910f1a1e243c287810ef21da43ae87590eaa1d443a687490e821cd439687290e4a1c7438a87110e121c1438086f90dea1bc437686e90dca1b8436e86d90daa1b3436486c50d821af435c86b50d621ab435486a50d421a7))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4432886110ba216442a8851109a21244228841107a20e441a8831105a2094410881d10322054408880d1012201440087f90fe21fb else 0x44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f) else (if page < 59 then 0x459a8b31165a2ca45928b21163a2c6458a8b1115fa2be457a8af115da2ba45728add15b22b545648ac1157a2ae455a8aad154a2a8454e8a91151a2a245408a7d14f229d45388a6d14d229945308a5d14b229545288a4d1492290451e8a39146a28c45168a29144a288450e8a19142228345048a05140227f else 0x465c8cb5195a32a46508c9d192232346448c8518f231c46368c65189a31246208c3d187230c46168c29184a308460e8c1918222fe45fa8bed17d22f945f08bd917a22f345e28bc1177a2ed45d88ba1173a2e645ca8b9117122e145c08b7916ea2dc45b48b6516c22d745ac8b51169a2d245a28b41167a2ce)) else (if page < 62 then (if page < 61 then 0x46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b2a36446c68d891b0235f46ba8d711ada35a46b08d591aaa35446a68d491a8a350469e8d351a6234b46948d251a42347468c8d151a2234346828d0119fa33e467a8cf119da33a466e8cd919aa33446668cc9198232f else 0x48aab7511eda3d347a28f411e6a3cb47848f011df23bd47788ee51dc23b7476a8ed11d9a3b147608ebd1d723ad47548ea51d423a7474a8e911d1239e473a8e711cda39947308e5d1caa39447268e491c8a38f471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a) else (if page < 63 then 0x4c229e01675a6ca4f9cb5996d0a7a95a90a97d5e2a7965b1097a56dba9025202b611563a6cf56cab1ad6a92b96522ab1215a229cb55629ab533bac89495cb08522c26744990acc15752c0e4e98a081696aaa34ecca8d569a2db055c29ca15ef27995a50b38d2caaa884eacb481628a48e4ad2b4a96a1ab8d else (if page < 64 then 0x524c97dd4c229484e36a3e15a5a4a54f48a01d38fadb95554aae5375a6d54c809bb526ba4b94e86b1693cd2bbb59f6abdd50fa6c15ad8b5a5692ab6a5502b3b15f12c0c4bdaa6654a6275a596ea6bd5bf2de54ef29a014e22ce54b0eab49673a6a1542c9669499a69a4e329325377ad684abaa8552512c3a else 0x9f7d69327d1545a9b4929fac0753cab5e149faa995500b40561b2709)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9285 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9285)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 15, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4111) : wantedMask i=outRhs i := by
  by_cases he0_32 : i<2048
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
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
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
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_44 : i<2816
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
      · by_cases he56_60 : i<3840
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
            · by_cases he63_64 : i<4096
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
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
