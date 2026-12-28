import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 37).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3d40f303c80ef03a00e603900e203780dd03640d8035c0d2033c0ce03340c803180b202a00a5026809502500930248091024008b0228089022008601b806d018805f015004b0128049012004701180450110042010404000fc03e00f403c00ec02c00a0024006c01a00640180058014 else 0x7201c707181c207041c006fc1bd06bc1ad06941a0066819906601970658195064c192064418e063418c062c1850610182060417405cc17205c016e05b016b05a816805981640584160057815a055c1520544150053c14e0534148051c13c043410c04281090420107040c10204000fe) else (if page < 3 then 0xa542940a4c27109b426709982650984260097425b09682590958253094825009342480918242090023a08e023708d023308c823108c022f086c21a084c211083820c082c20908101f907d81f507cc1f207c01ef07b41ec07ac1ea07901e307881e107801df075c1d6074c1cb07281c9 else (if page < 4 then 0xddc3760dd43720dc036d0da83670d983640d8c3620d843600d7c35e0d483510d3c34e0d343400cf43360cd43340cc43300cb83270c983250c903170c583130c182e10b7c2db0b542d20b402ce0b002b70ad82b50acc2ac0aac2aa0aa42a80a9c2a20a842a00a7c29e0a742980a5c296 else 0x1144450113c44e113444c112c44a111044310f443b10e843910e043710d843510d043310c843110c042f10b442c10ac41e106c417105840c102c40a10244080fec3db0f603d70f583d30f483cc0f103c20ef43b90ed43b40ecc3ae0eb03ab0ea83a90e743990e5838a0e243880e1c386))) else (if page < 7 then (if page < 6 then 0x13b04eb13a84e913a04e713984e513904e313884df135c4d6134c4cb13244c8130c4c213044c012fc4be12f44bc12ec4ba12e44b712d84b312c84b012b84ac12ac4a1128049c126c49a12584941248490123c48e122048311f847d11f047b11e847911e047611d447411cc46911a0460 else 0x16505931644590163c586160c57c15ec57915e057715d856c15ac56a15a4568159c5661594564158055f157454f153854d1518541150053f14f853d14f053b14e853914e053714ac527149051a1450511144050f143850d143050b142850914205071414504140c4fe13ec4fa13c44ed) else (if page < 8 then 0x194464f193464c192c64a19246471914643190864118d463318c863118c062f18b862a18a4628189c624183460118005ff17f85fa17e05f617d05f317c85ea17a05de17745d9175c5d517485d117345ca17205c216d85b516d05b316c85b116b45ac16a85a916a059d1668599165c596 else (if page < 9 then 0x1c947241c887211bc06ef1bb86ed1ba86e81b9c6e61b946e41b8c6e01b5c6d61b546d31b3c6ce1b346cc1b2c6c51b106c01af06bb1ae86b51ad06b31ac86b11ac06ab1aa86a81a906a21a586951a506931a486911a146841a0c68119f066a1998660197c65c19646561954654194c652 else 0x1f287c91f207c71f187c51f107c31f047bf1ef87bd1ef07bb1ee87b91edc7b51eb07aa1e587951e507901e3c78e1e287891e207861e147841e087801dfc77e1df07791ddc7741dc076f1d987611d8075f1d607561d5474f1d207461d0c73d1ce07351cd07321cbc72e1ca87291c9c726)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x21c086f2184860217c8582158854214c8522144850213c8492120847211884520d883520d082b20a882920a0827209882520908222084820207c81e207481c2068819205c813204480f203880c202c80920087fc1fe47f51fcc7ef1fb47ec1fa87d81f5c7d61f547d31f447cd1f307cb else 0x247491c246c91a24649182458914244c912242c905240c90023fc8fa23e48f823c48f023b48eb23a88e9239c8e623948e4238c8e223848dd23688d923608d623548d4234c8d223388cd232c8bc22ec8ba22d88ad22b08ab22a88a922a0899224c890223888d221c885220c87321c8871) else (if page < 13 then 0x27489ce27349c9270c9b926dc9b626c89b026b09ab26a89a826949a0267899d267099b2668998265c9962654994264c97d25f097a25d897525c096d25a8967259896525909622584960257895d257095a2564958255c9562554950253c94d250093d24e092f24b892d24b092b24a891e else (if page < 14 then 0x2934a48291ca452910a422900a3e28f4a3c28eca3a28e0a3728d0a3328c4a3028bca2e28b0a2a28a4a282898a222858a122844a10283ca0e2834a0c2828a092820a072810a0328049ff27e09f627bc9ed27b09eb27a09e727949e327889e1277c9de27709db27689d9275c9d627549d4 else 0x2ad4aaf2aacaa92a9caa52a8ca9d2a6ca972a54a932a3ca8e2a34a8c2a2ca8a2a24a882a1ca862a14a842a08a8129fca7e29f4a7c29eca7a29e4a7829dca7629d4a7329c8a7129c0a6f29b8a6d29b0a6a29a4a68299ca662990a622984a60297ca5c296ca5a2964a582948a512940a4f))) else (if page < 18 then (if page < 16 then 0x2dccb712dbcb6d2d9cb572d4cb4f2d34b312cc0b2f2cb0b2a2ca4b282c94b232c88b212c80b1d2c6cb1a2c54b142c4cb102c3cb0e2c2cb0a2c24b052c10b032bfcafe2bf4af82bdcaf62bccaf22bc4aef2bb4ae72b8cae12b7cadd2b6cace2b34acc2b20ac52b10ac32b00abc2aecab7 else (if page < 17 then 0x315cc55314cc51313cc4d312cc49311cc4530fcc3d30e4c3730d4c3330c4c263090c223080c153044c0f3034c0b301cc053004bff2fecbf92fdcbf32fb4be52f8cbe12f7cbdd2f6cbd32f14bc32f04bb32ec4baf2eb4bab2e8cba12e74b9b2e5cb952e4cb872e0cb812decb792ddcb75 else 0x3564d58355cd533548d4d351cd44350cd4234f8d3d34e4d3834b0d2a34a0d263470d163454d14344ccfd33d4cf033bccee33acce93390cd53350cc332f4cbb327cc97324cc91323cc8d3214c833204c7f31f4c7b31e4c7531ccc7131bcc6d31acc69319cc65318cc61317cc5d316cc59)) else (if page < 19 then 0x37b8de3377cddd3770ddb3768dd8375cdd53750dd33744dd0373cdce3734dcc372cdc93720dc73718dc5370cdbd36f0dbb36d8db136b8dad36acda936a0da73698da33688da1365cd933644d8f360cd7635d0d7035bcd6d35acd6935a0d673598d653590d633584d60357cd5e3574d5a else (if page < 20 then 0x3bb8eed3bb0ee93ba0ee73b70eda3b58ed53b1cebd3aeceb93adceb53accead3aa4ea73a84e9f3a74e9b3a64e973a4ce913a3ce8d3a2ce893a1ce8139fce7d39ece7139bce6d39ace69399ce55394ce4538fce3d38e0e3638c0e2c38a8e283890e143848e103838e0c3808df837c8df0 else 0x3e40f803df8f7a3de0f773dccf723dc4f703dbcf6e3db0f6b3da8f693da0f653d8cf5d3d70f5b3d58f443d08f3f3cf4f3b3ce0f373cd8f353cd0f333cc4f303cbcf2e3cb4f2b3ca8f293ca0f243c8cf1f3c78f1a3c64f163c54f143c20f073c0cf003bf0efa3be4ef83bd0ef33bc8ef1))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x40a10274099024408d021408101f407501c406d01a4065018405d01540510134049011401d005400d0003ff8ffd3ff0ff93fdcff63fd4ff43fc8ff13fc0fef3fb8feb3fa8fe93f5cfd03f3cfcb3f28fc93f20fc53f10fc33f00fbf3ef8fab3e90fa33e7cf9e3e74f9c3e60f973e58f91 else 0x42cd0b042bd0ae42b50ab42a90a942a10a642950a242850a0423508a4225088421d08141f907d41d507341c506a41a50684185060417d05e417505b4169058415d056414904f413904d412d049412104741190454111043410904040fd03d40f103b40e503840dd03640c102c40a9029) else (if page < 24 then 0x46bd1a946a11a7468119b4665197463518b462517f45f917d45ed17545c116e45b1163458115e4561152454114f4525143450513b44d113344c512d44991244465117443510c442910643fd0fe43d10f243a50e743890dc43690d943590cf43350c643150c343050bc42e90b642d50b4 else (if page < 25 then 0x4c8931f4c793164c513084c192fa4be12ea4ba52e74b752d94b5d2d64b2d2c64b112b94ad12b34ac52a74a912a34a6528949e527849a9268499925849552534941246490d24248e923948912214865211480520047d91f147c11ee47a11e247851df47611d347451c747151ba46e51b7 else 0x5049411504140f503940d503140b502940950214075019405501140350054004ff93fd4ff13fb4fe93f94fe13f74fd93f54fd13f34fc93f14fc13ef4ea13a44e713974e4d38d4e293824dfd37d4dcd3724da93674d8d3624d713564d513524d213464d1133b4ce53384cd93304cb132a))) else (if page < 29 then (if page < 27 then 0x51c547051bd46e51b546c51ad4665195464518d4625185460517d45e517545c516d45a5159454514d4525145450513d444510d442510544050fd43e50f543c50e943950dd43550d143250c543050bd42e50b542c50ad42a50a5428509d4265095424508941d507141b5069419505d416 else (if page < 28 then 0x53754dc536d4da53654d8535d4d653414ce53214c653094be52f54b952e14b752d54b452c54af52b54ac52a94a8529d4a652954a4528549e526d49a526549852554935249491524148f523948d523148b5229489521d4855211482520548051fd47e51f547c51ed47a51e547851d9475 else 0x54e153454c953154c152e54b552c54ad52a54a5528549d526549551f547951b54695195461517545951554515135449511544150f543950d543150a542550353f94fd53f14fb53e94f953e14f753d94f453cd4f253c14ee53b14eb53a54e8539d4e653954e4538d4e253854e0537d4de)) else (if page < 30 then 0x58115ff57f95fa57d55f157b15eb57a15e257855d757595d4574d5d157395ca57255c8571d5c656f95bb56e95b756b15a956a15a4567d59d566d59a5665596564d592563558c5629588560558055f157b55e957655d157255c556e55b15665595551553d54d55255485519545550d53f else (if page < 31 then 0x5bc16ec5bad6e65b616d65b416cf5b396cd5b116c35af96bc5ae56b65ad56b15ac16ae5ab56ac5a556945a496905a396895a196855a0d67f59f567b59e967959e167559d166e59ad6655991660597965a5961657595964d5921646591563958dd63258a962958a1621584960f581d605 else 0x5eb57a85e7179a5e657945e4d7905e2d7885e197845e0d7805ded7795de17775dcd76d5db17665d8975e5d5d7535d4174f5d3574c5d2d74a5d1d7455d117435d0173f5cf573c5ced7375ccd7325cc572e5cb572c5cad72a5c957205c7571a5c5d7145c4d7115c4170f5c117025c056fd)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x615d853613984a611d8436109841610183d60f183b60e983760d983460b982d60a182760998256089821605580f603180a600d80260057f85fd57f35fc97f05fb97e85f957e45f857e05f7d7dc5f617d55f517d35f497d15f417cf5f317cb5f217c75f117c25ef17bb5ee97b95ed57b0 else 0x65ed97765cd97265b9969658195f6565950653594a6521947651193364b992d64a1921644590c64018f963e18f663bd8e663758dc635d8cf63318c762fd8bc62e98b862d18b262c18a2628589f62698926245890623d88b6225884620d87b61e986f61b586b61a1861618185f6171859) else (if page < 35 then 0x68e9a3668d5a2f68b9a1e6875a186851a0b6825a066815a0067ed9f767c19ea679d9e567919e267759d767519d367499d067359cc67299c8671d9c6670d9c267059c066f59bc66ed9b866d59b466cd9b266c59ad669d9a666919a26661996664598d663198b6629987661998465f997d else (if page < 36 then 0x6d65b546d41b4d6d31b4b6d29b496d15b446d09b366cd5b2d6c91b206c61b116c35b0a6c19b036c09b016bf5afa6be5af76bd9aef6b99ad76b4dace6b25ac36b05ab46ac9aa86a9da8d6a31a886a09a7669d5a7469cda7169c1a6d69ada6a69a5a646969a59693da4e6931a4568f1a3b else 0x6fa1be76f8dbe26f81bdf6f79bdc6f69bd96f61bd66f4dbd26f3dbce6f35bcb6f29bc96f21bc76f11bc16f01bbf6ef5bbc6ee5bb16eb1ba56e89b946e31b886e1db856e0db816e01b7f6df5b7c6dedb796de1b776dd9b736dc1b6f6db9b6c6dadb676d99b656d91b636d89b616d71b5b))) else (if page < 40 then (if page < 38 then 0x73cdcef73b1cea7391ce37381cde7375cdc736dcda7359cd57331cc77319cc47309cbf72f9cbb72a9ca57281c9c7269c98725dc897205c7971e1c7771d9c67718dc5a7155c537141c4f7139c4670f5c3a70ddc2d70b1c277081c11703dbff6ff9bfd6fe9bf96fe1bf76fd1bf36fbdbeb else (if page < 39 then 0x76bddae76a9da976a1da4768dda0766dd9a7655d92763dd8c762dd8a7625d87760dd7475c9d6f75a9d6975a1d667591d60757dd5e7571d5b7569d59755dd527545d507535d4c7529d44750dd4074d9d3574c9d2f74b9d2c74a1d247489d21746dd1a7445d06740dcff73f9cfb73e1cf5 else 0x7935e4c792de4a7921e467915e447905e3b78e9e3878d9e3378c5e2f78a9e28789de257891e237885e1d7869e197861e17784de0b781de0277e1df577d1deb77a9de77795de4778dde27781ddd7771ddb7769dd97761dd77751dd3773ddce7735dcb7729dc57711dc076fddb676cddb1)) else (if page < 41 then 0x7b85edf7b71edb7b59ed57b51ed27b45ed07b39eca7b25ec27b05ebf7af1ebb7addeb67ad5eb37ac9eb17ac1eaf7ab5eac7aadeaa7aa5ea87a9dea37a89ea17a75e9a7a61e977a51e917a41e8f7a39e897a15e817a01e7e79f1e7579d1e6c79a9e68799de657991e637985e547949e4e else (if page < 42 then 0x7e05f807df5f7a7de5f787dd1f707dbdf6d7db1f6b7da1f677d95f637d81f5e7d71f5b7d65f587d59f547d45f4e7d11f3f7cf9f3a7ce5f367ccdf317cadf2a7c8df217c71f1b7c69f127c15f037c05f007bfdefe7bf5efb7be9ef77bd9ef57bc5eee7bb5eec7badeea7b9dee57b8dee2 else 0x81020297fd5fdb7f69fd97f5dfd67f55fd37f49fcd7f31fc97f1dfc67f15fc37f05fc07ef9fb97eddfb67ed5faf7eb5fac7eadfaa7ea5fa87e9dfa37e89fa17e7df987e55f947e4df927e45f907e35f8b7e29f897e21f877e19f85))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2740 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 52, refAt (2688+i.val)<8257 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2740) : refAt i<8257 := by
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
  · by_cases he21_32 : i<2048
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
      · by_cases he26_29 : i<1856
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
    · by_cases he32_37 : i<2368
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3203, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2740) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3203, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 221905946356357 127728275343216178 385554333172835210 378241923479175618) (.w4 233279501802081914 176279775318714482 72272194290259142 201045256663403554)) (.seq (.w4 58479512532624890 58618957150226042 118717970675732130 195698284435541414) (.w4 255510681837309374 133212716630092490 168114149105142906 384013990394669510))) (.seq (.seq (.w4 75931411156281022 94649437863086478 248765199541535314 187116617779059858) (.w4 58761451285449370 122797506711193218 123784739305753722 385417409428260470)) (.seq (.w4 91976013969693850 256780677940975034 383064012459551394 372612943864079241) (.w4 114496073904627678 91975760538175494 58055990030833082 153482093348068446)))) (.seq (.seq (.seq (.w4 105488865807896266 376273394175382186 5137052899453634 385558928668164102) (.w4 378241923491627214 364306107733184034 3172303811189226 122937819063324322)) (.seq (.w4 348962667750297054 7538872645757439 200906675539083470 184017597120186582) (.w4 20900146339582986 248759410157882958 187114513115847598 124908272786674578))) (.seq (.seq (.w4 348958699137865282 312658164011801503 130539636146373038 114071666429990262) (.w4 248198139474283826 3174185110022494 72842553146023930 201055190988294170)) (.seq (.w4 124907950765313446 130397348266317378 176279414511049878 168116902078122934) (.seq (.w4 80296808260381126 58198728965293782 57493022884038258 101121674291907606) (.w4 385417409428522622 385135973195127962 183989521969261218 268888173588588934)))))) (.seq (.seq (.seq (.seq (.w4 198933515843735074 350374302261814974 301539992652808262 195700440721982518) (.w4 43002426235097354 233277766415229430 383062908487795690 10495635464857533)) (.seq (.w4 3178175155479578 124632381237176966 153480203322068686 176280827707595238) (.w4 198933751935599194 55661828303464126 233277766676324130 280956414190229014))) (.seq (.seq (.w4 269301667389308934 301539992652808262 200906297416549202 383024257927153234) (.w4 153480203354974014 176280827707595234 198933751935599194 319972535246759614)) (.seq (.w4 1060369721526086 5137526341304446 269301667151937570 38359970278606830) (.w4 383020976539773474 122937943547909494 233135628866363174 69740805143996530)))) (.seq (.seq (.seq (.w4 187111137228294046 256642285529269226 57493022871853950 112529953671152838) (.w4 108862218971057598 195698284373804678 168114149158100118 101126012504575690)) (.seq (.w4 385417409428522622 256781618583510170 348969041652689602 325173973538217767) (.w4 3178174903025810 280564089641837146 112529953671152838 257342476868980258))) (.seq (.seq (.w4 91975167905176726 233143132212237754 123784000672442482 58761223599621750) (.w4 58337473576371842 153482093348068446 342063541511193178 384013990394664470)) (.seq (.w4 66500573411911358 87189311685994034 115758588087313202 200906567935142430) (.seq (.w4 259170264854236710 353472842849125554 257342562762822158 105488127155838102) (.w4 95495516369783350 123780826531563454 57635577095849590 57774506410313314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21185675899247710 131104806756090858 124632265273026367 79878099478875854) (.w4 335873643135966962 298719238473190822 298996929303351706 211142744540450)) (.seq (.w4 201044814263819750 153480357946402198 82122697764051426 58618957150227902) (.w4 132224650628238138 3167669551563354 61576536072462330 176283627741054582))) (.seq (.seq (.w4 288065103847954922 12882318723454285 4444344129224734 211263017394482) (.w4 127725169834794806 132090042301884290 3178175170158586 257342476863481662)) (.seq (.w4 195698284417457302 364306103571518122 58197157064808938 21188854173075058) (.w4 198942878741107910 248479610092464478 153480358083633118 385421331038018690)))) (.seq (.seq (.seq (.w4 12878409300420286 16124151452336682 277753647615902946 211151348106086) (.w4 4996337905762306 128011648721824290 280571554084366142 385420050798805994)) (.seq (.w4 233420239267899506 130397348266317334 153479610672289354 256780678024989238) (.w4 348970085329742530 385306127130334743 118573110023622053 133215830512961138))) (.seq (.seq (.w4 123923109436038298 382175692723652230 97472472511882446 112386291221073610) (.w4 331508929882655507 287041677438422030 298296918457256722 153480358062134850)) (.seq (.w4 242845343016492162 100847810171409987 329820505363646062 257627825845249226) (.seq (.w4 62139473107553206 314478860480586015 190040911734712842 180496501053139338) (.w4 29915183829418754 375423106376078446 14566869321450618 252553425148779138)))))) (.seq (.seq (.seq (.seq (.w4 333062887879934250 233701735787080210 132936674738382578 127726634430958634) (.w4 72277713557460342 58197401769544754 133211917755157302 176279831175564922)) (.seq (.w4 131801304335585546 168112826186665086 200906559418076878 191941399355133398) (.w4 102107249085844313 131099051425080202 249704316627258294 252705866495231038))) (.seq (.seq (.w4 94622483878975866 115906996155648222 10490558699871946 5137457653557678) (.w4 310123823766896642 350795321736636946 201044389383575246 127723327388978874)) (.seq (.w4 320111169032492406 72272477802537162 58196744672708262 245803879694535486) (.seq (.w4 244259014375310082 340103855255526166 127300930188287710 257487088415215306) (.w4 105487431348328010 21184967215745590 256780678024992322 348962036294160034))))) (.seq (.seq (.seq (.w4 103092282637065951 29071621184130702 279294140522497282 131245166204096070) (.w4 251434526013722230 235947521548060142 278179321612668554 5003892664110626)) (.seq (.w4 229903537008608282 110554911912863422 229476350974167802 102110947058320186) (.w4 20056030801109102 289999763091292170 133215048792742930 21184967153880698))) (.seq (.seq (.w4 131100992814126658 200906559418076878 115901266680548402 58618957157174970) (.w4 124626823685151890 257485207183764170 118574458624086542 127162447725928542)) (.seq (.w4 168114149040006282 376265109129595602 255510681837308686 385135973195127962) (.seq (.w4 51696012332313250 358678815642943490 76923974641194094 130257925099424206) (.w4 333811362 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1413,4138042411244314063247342452326417),(2737,5172596343621420514614885307621515),(2738,2854842513640153787227600503368811657605300362),(708,2854842513640214634452180033534984360897536146),(1424,42373686137964552256559380794377502792),(2355,2810068140358384122531128300901316416837394439),(2725,3825077777846940101628914327950913727829937735132395603015180727752964729918995013639),(1975,1563321320023541618583781997013027354843262195476952498193),(732,1173642723297607184686723096733),(2367,2620574424274391361750213928017840756679122951),(2546,1114681533378614217597078716422315344829829620450909104417192387401226182332799176044177918048789587453964227628211683332)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128569827012187729 235947501106407371 371629013870910530 10495880023442234) (.w4 244393223509576746 133211148793619402 131100992761172234 350792237919442514)) (.seq (.w4 168114548446401038 371663171909919774 33002999219552293 235953595479425038) (.w4 15833854707047490 371621235748705654 131804632979940382 132651214027951758))) (.seq (.seq (.w4 118574480154371826 371663171909915306 322361847975323605 361062346522038682) (.w4 70521231975106 127166489410215462 176277683573826698 131100992826573402)) (.seq (.w4 95494180639936206 99574803213126122 116323582240294918 346573918477289094) (.w4 112531383824092606 162630025619507766 58055990010907506 291541325877943390)))) (.seq (.seq (.seq (.w4 200769433984245470 105488818549362954 385135973208762822 4971947882392226) (.w4 229906243108013614 305893069667149502 127308399293045238 131804658820916978)) (.seq (.w4 103095173197922906 371657901977439530 158550115753459833 364307452055329270) (.w4 229905392780512798 115900467875620822 123782171121749690 89301061052467206))) (.seq (.seq (.w4 124345374209672838 58621164772462286 255517807492793970 257342476863479518) (.w4 176279831175699610 242704605528133898 168116902179177050 131812376902177990)) (.seq (.w4 385131570895981266 383586159058463174 133352521994407194 131806037415371042) (.seq (.w4 245801105105817022 45783976826441994 254954603804165334 230605511051910226) (.w4 298440112888945686 43700422725140694 193303900448817434 295337621461336086)))))) (.seq (.seq (.seq (.seq (.w4 59883953771315362 244116627522266362 245809686490320510 200769880608017954) (.w4 242705017889690514 97464733046083190 256780677900602494 299709472248932030)) (.seq (.w4 201043594484843722 265786751911924846 333059250019969650 68196081283956878) (.w4 126876742336319118 153479610685001250 242709634993163190 112522596327689846))) (.seq (.seq (.w4 374161888511502014 358391967620991130 75513649072770618 200908900162278410) (.w4 58197324487526634 57493022853105266 255510699017701458 176283632101691658)) (.seq (.w4 322640839235708606 4894512519119602 271562537936421005 244393992165591386) (.w4 127158466160302886 130544189091161842 131806037412744906 131099197491186386)))) (.seq (.seq (.seq (.w4 94226628345269966 99575125328729678 109290641959756954 115901356835931750) (.w4 58618957157174970 58198729181437074 118579196114962034 382184411512905822)) (.seq (.w4 278030814586546090 112525740295258714 105485554468723442 195706960296088234) (.w4 256787266509544598 109539120046353090 244538844445870426 309411516420661750))) (.seq (.seq (.w4 128004630575515598 200904991715428374 58055990017854302 109290641959756954) (.w4 132230667876501094 131804658820916978 357266798026097242 4267371382379410)) (.seq (.w4 180495856757711826 79168748111735178 292104554836463178 243975890099440470) (.seq (.w4 329687945618328618 115907490209801970 123782171121749690 102389875093211298) (.w4 58764036936239338 94367352920671862 118575403536682454 385411383589670542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158552443853938782 128002972667553706 131803632214417118 257342476868980258) (.w4 176279831175699610 242704605528133898 195701548681069146 256781258013741738)) (.seq (.w4 4969482603801282 193313104651159086 118152748695754322 127305977023499970) (.w4 21184967228853882 58197990246386390 6693119466245134 233704986798530726))) (.seq (.seq (.w4 294107293725825434 252701360907689325 294077250780602886 6826715259930094) (.w4 193314573202030594 132930163487348306 379082135063827346 6515009195413134)) (.seq (.w4 36247099689343538 19914356749959362 252701876268899894 6590127185927146) (.w4 50595429866217601 42151090639798278 8234244995489362 6550561987166210)))) (.seq (.seq (.seq (.w4 244537521433677382 193306056377043822 128005584212004522 320112380217591630) (.w4 102388728552826022 68190626729625254 62138580021743246 287042506540256790)) (.seq (.w4 130258663673503454 105485554468723446 195701187881275658 384013719759557290) (.w4 385135994766167674 152359769903310526 175471561223639930 90994691383829385))) (.seq (.seq (.w4 110137635549547678 112525817546737918 374014867452039462 345730764921186034) (.w4 68611653818454954 58055989982858422 345764686598446174 72831794431988265)) (.seq (.w4 374578471314198070 289435443043303566 188104404522049558 257342382420594982) (.seq (.w4 253546236973358234 247635335494572498 345767474119250810 257342309316634037) (.w4 90995179977940122 156016630826602502 97049929414288822 5279779764374702)))))) (.seq (.seq (.seq (.seq (.w4 353611153606270 40323491651586058 205558219488173806 289574759122803418) (.w4 253545695830155266 253124063180560858 242704605552647046 322078062222803095)) (.seq (.w4 27236601697215434 335449403532968698 172343686790579578 289154977532939962) (.w4 49472373543214042 21181157397037846 109847815242321130 492591946730334))) (.seq (.seq (.w4 58763349720503238 36522488510875254 133352564936347102 232435050916415106) (.w4 118579131811438086 5285148505874454 257487097123376674 253405576813157334)) (.seq (.w4 112523644407847806 97468117442825142 633487365875390 238771854238613638) (.seq (.w4 288309581925525618 232857912084467234 247916810471283702 26534249168604834) (.w4 131946697515936138 318985565482324770 346566196340794286 21181157397038462))))) (.seq (.seq (.seq (.w4 492583431507390 58200399767081926 124907400724939778 58058283543891414) (.w4 255520672128897402 245520549467065642 128002972667551782 345729047143582418)) (.seq (.w4 257342382353877558 253546236996295810 247635344085687322 247914439765068926) (.w4 348970321553987146 232579769942842247 112381356495251527 379188174754483678))) (.seq (.seq (.w4 128002818079140382 276487229194702542 185005623953139774 114492152358045506) (.w4 57640765711124414 131097122917254774 242983275847026274 364307821445982558)) (.seq (.w4 188104412858359766 303084183554953510 250730946063313350 247916810453195814) (.seq (.w4 384013990342502470 198374842722133694 4714708012013063 72836055039551906) (.w4 278627248296627766 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1633,220527234488148364347348805615326895153159),(34,164709627023145465345396144416409880985606),(2089,10466099718273080840386998813392901),(46,1066730646760508115089331815888173091112265235149910769671),(1426,430852099373296762103189979153),(2413,82421345071799715405781814161809350829),(1761,4766797108959176134434328534040593),(2577,8265073677012606459934),(1442,675162589758734014648054713370726563053644),(2153,505132130278846931548210708497),(1409,554659706595294790337306370112),(1979,68136683442249217990914229401175265751610983038769588925420216170878628450608196142301190)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108590089843187437 242005492264933074 257483120011320202 251998210517309918) (.w4 41275747375193114 41456856366908590 70375524336754 46242970346133930)) (.seq (.w4 276204976680797470 124347822477869658 271422650974539470 58055990030835574) (.w4 178251672178993266 146726328708176822 242853271612623414 105490313389480690))) (.seq (.seq (.w4 251998197634902086 250731573105466358 256783409628912094 133211917883878082) (.w4 279410818974427590 242290626533330038 39337320138713795 322923182791132102)) (.seq (.w4 183603806778885318 321802329820169282 58055990015757494 355299586896105986) (.w4 34979534615029574 252415896036776426 152634923800534158 133213730184959474)))) (.seq (.seq (.seq (.w4 238346128671844806 348970321318582910 352629272882746895 233419387901808306) (.w4 132374351844419686 233420827652434387 301922099610063426 71680887298558)) (.seq (.w4 4581671400052402 233414200329574094 126882119498927650 39055685074922006) (.w4 32863240802215774 350788329316745218 204427380381647846 131240845487968818))) (.seq (.seq (.w4 71286653965241886 352338383100775722 102249567076558490 57915269696523058) (.w4 106893401713871874 352625660727460442 376687759824595478 235528252067752370)) (.seq (.w4 132370890137213482 73256669548056034 375567997240650163 125048468977420322) (.seq (.w4 5138556886100403 21182304114123738 375140854332199670 299428822745944826) (.w4 73397883786432946 58065816854924854 255508985300978594 34979534664050546)))))) (.seq (.seq (.seq (.seq (.w4 233420973725122666 169382014831104738 238624296654148230 375603821536153266) (.w4 98026789586676301 105208834059086410 354589293796174415 71371650696286)) (.seq (.w4 230323932706701454 21182347092367742 381759480404842186 381057416573692510) (.w4 105204079374958698 187397104816690738 125056719749582454 133211917756995086))) (.seq (.seq (.w4 238346128671844806 205377243660226226 384291415161510378 195982984958515942) (.w4 349527816892098995 363460643532380650 153731288133602994 91974184499225706)) (.seq (.w4 205381946408242094 170088378238573574 352763683691500210 354589293796173611) (.seq (.w4 71371650696286 44403749174706318 381757470360142426 126886414601492174) (.w4 235672112002829858 130256361674578550 73256669548056850 199917716260459186))))) (.seq (.seq (.seq (.w4 72130133000559334 263824076369763434 73259964015517086 168397097166899766) (.w4 352765908574999758 127303120913501666 198697868127185350 38352277716403673)) (.seq (.w4 338544034869085682 108441312237256850 193586182666529290 351635893963788822) (.w4 291689983368176842 132370924497997514 91975155073096850 233419392999950370))) (.seq (.seq (.w4 35259879904586378 112527179174188574 96479136780035275 244955679633122186) (.w4 62137836869985482 256780686575872650 378521375876752587 71286821579335270)) (.seq (.w4 127305530392512118 257487088651407026 73256669566536618 383169380599671270) (.seq (.w4 90992409647360454 162907518982358950 373915731940245599 373871914568583077) (.w4 268879128269357562 118858965931982942 162906780531762066 233419393085279778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 301922069487880122 3167669413020870 118152254765826139 32869348212020838) (.w4 162915198385455106 248474236916010366 68195433041959826 331374269908454118)) (.seq (.w4 201190508128437226 377391446995704298 73265543209358878 195982091606363618) (.w4 257627830174946510 376267737585753218 384006276616231466 39759532603775607))) (.seq (.seq (.w4 15838925665698778 71287435598430246 2181605303848502 164735435617927190) (.w4 21182347388716662 32161731229976178 384294378743464006 3735812200146802)) (.seq (.w4 204006112606886918 242287422611068558 170648970083895862 127304331920479746) (.w4 235672112229191370 348970321318582910 73265517433887271 255519576758356534)))) (.seq (.seq (.seq (.w4 197670546344840674 384006276744678946 205269593402842070 5529979992611294) (.w4 198511750169559058 2326238155579694 70444063209759306 102115091678824398)) (.seq (.w4 112522746621529534 58197921500302634 99855019933638622 196969912692447990) (.w4 235670621667267230 232576437124271794 252000396613327898 348961808787118718))) (.seq (.seq (.w4 4997879521778219 15833188909253370 156856558744830778 244394271690923606) (.w4 122937943572024182 248060343848209378 58761210760596930 72558518275081830)) (.seq (.w4 242845583503591422 241861924400596974 91974184524258014 132370928793226954) (.seq (.w4 257518235494456470 62560852597615261 255517669748967030 169382014900439830) (.w4 197669008807632022 250727875272183330 253123470476643950 252000396613327906)))))) (.seq (.seq (.seq (.seq (.w4 235531297438636670 46654641790887614 2323674222364038 164737299792336570) (.w4 103101972275865178 112522746644073274 58196736084479274 58055994482040798)) (.seq (.w4 255512129413126902 156154469074537014 127302824395608818 253264843575206938) (.w4 253545682940271642 235531297314511854 238627719616466610 348970085096172194))) (.seq (.seq (.w4 274236743779396039 58196929367580446 347696257895696414 364586732211346438) (.w4 312202653675493866 107602363530421110 347695046675072818 196542134061960846)) (.seq (.w4 384045262170034074 16687105659839505 180082930002886990 233142698296936714) (.seq (.w4 205414067409459746 40602784837868010 35959590100860934 305235077279580170) (.w4 359799059142347737 354310589226230042 44263260895126394 15135166535110318))))) (.seq (.seq (.seq (.w4 53832701332627210 240450009763349562 128850116362443450 280280668749768338) (.w4 140674406080907034 205414067512613906 247775471670077562 256924181627084886)) (.seq (.w4 71849689944235182 109848893246998322 334324985281318030 242429620271524514) (.w4 328552235895923171 133352595068748614 352391512261886 129698233884443770))) (.seq (.seq (.w4 106758913426401266 12461106813275482 81422519138853394 361915747945752798) (.w4 161922412733606422 40039817799472218 353181619912990 40602784747029626)) (.seq (.w4 252418954087832194 291262230308130466 118434623317775835 291260254567735578) (.seq (.w4 28790455684011098 117025753559509215 197105539120172518 307590407363167038) (.w4 129834359797781822 77302330 0 0))))))))
def a2 : List (Nat × Nat) := [(2736,5530931936300490324768367958452311578569818176),(1164,7600977378463554887708),(2707,1569466269608273022123044023044053215352121777166603780126),(2668,70729761370794371670671424),(2354,23295302988810620748415362249405207251648151535633),(2656,49850106749744232257109279648661233681),(22,4137921078309757647547352150581255),(246,5976901904885605031667646202632905009710374923),(2673,6420196573571411329041),(2728,181106453714286304606029759097920971731237537812316176),(2168,7012966329342537621722222363783792509644903549215277015943769037849477136),(1398,18038834630719430041762587133216637968165724695402364501628330582499544342260179862403136344002753007780842823692),(2555,1766078103204021554219724531216453077374874777226327004702741507735557),(2615,90671613403096509487226885),(589,85302456747424985176087007898130954999220072769618931688149734321940607536703888940177079913623681595785590631740635309699997701)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 359663750490556725 112666379167929702 55949158256158754 238762379503272446) (.w4 240597005018929654 161922356784994994 252414057930886734 63973741944708098)) (.seq (.w4 305193532206417634 109849060776676586 58759879303957490 100700763201406566) (.w4 104921990461066038 258472289724599958 258753713044658922 291260254618984914))) (.seq (.seq (.w4 233419391935293486 71852455844453382 29485829073963003 348823463498547634) (.w4 290694817828383118 355583334003581314 55802498069242434 131102320073572358)) (.seq (.w4 348962624831166946 15270917582267555 348958686292153438 26389715754591175) (.w4 82546494909382822 192883410080173650 113790191677907015 290700878079658122)))) (.seq (.seq (.seq (.w4 192886571155001742 129831254306523118 35818410226427042 277753381106417666) (.w4 175294582802293358 258613018396399102 109848334871627366 58055989982858422)) (.seq (.w4 233279501779672158 355295790451991106 131809954652170342 129841105892910782) (.w4 35431257564712478 65517258897297777 174162880372345290 30189117049735150))) (.seq (.seq (.w4 127016165314727530 348825525081279546 44966707833800474 232294309242801970) (.w4 10062986190330254 492591965471870 252279144128644106 361769547109047294)) (.seq (.w4 258756217120558754 131098724950809782 72272194309523250 131247455536880098) (.seq (.w4 274234531810188134 355294991350697678 58055990015762898 363884659795893342) (.w4 376554633041348602 81849493514725054 84100079204471687 87893252353493290)))))) (.seq (.seq (.seq (.seq (.w4 128846070400846175 128566043137086558 192882907665205598 355583939591865182) (.w4 2746083993912814 260436034314240002 197948628427808470 247631903765500790)) (.seq (.w4 89305828604582634 115336143435401222 255510664656915714 308574062344477162) (.w4 363887618909736610 82588370947615182 238771411859215233 493816050681130))) (.seq (.seq (.w4 44403740800123918 132788339496393730 133349863408995838 319406992079919978) (.w4 338977727716597362 104923798571654318 107603106643257202 255510681837309450)) (.seq (.w4 376554633041348602 35863524747188706 235806900874576913 136874902094420610) (.w4 233273480086228894 355295790237817314 376273196434663526 35863524813646286)))) (.seq (.seq (.seq (.w4 189508519254886497 129690491031725426 110129895995807038 128286144304318722) (.w4 19211257889232230 129838933946738798 337312693369115506 235948063540446585)) (.seq (.w4 328982801841461818 281827720394768938 81417103019941394 44970972941194330) (.w4 197108871841913858 29064982321861899 113797570363723366 189506955893607482))) (.seq (.seq (.w4 258331556296336754 76072106495122614 31033155209860582 24674538846881150) (.w4 128991747129803494 88174723077573178 249179680972543334 21325202312069482)) (.seq (.w4 128855815785614394 361769547259258226 89305828604455402 197253049726340278) (.seq (.w4 299841221108633294 310396537033523766 348962624796955506 43139959599956683) (.w4 183315945158672458 40854423753659250 92114088613577058 364158837561960486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132231548454375018 88175994551702847 197249472224495754 356815754464921070) (.w4 128710272445776730 44973519796769670 3879740830325762 71775384180198)) (.seq (.w4 310396537028682058 132226892668801906 347559213089662654 21050899819336698) (.w4 112664411908279886 133349536991481342 131245239346207594 260443091242781662))) (.seq (.seq (.w4 44967859000124010 197388616126239602 113084893393126394 107597668978067742) (.w4 131100172361468394 355293565375678086 258753755994463414 58055968495314338)) (.seq (.w4 71854285669083238 304637776370929314 71892321899588074 128850769108214797) (.w4 36529914799259662 131098746591577906 61997095088753678 242568906260031174)))) (.seq (.seq (.seq (.w4 195559033130523822 205414067513793554 233422421165287470 361952285266483682) (.w4 192603150573832653 30194025999963398 235807098526699114 53270752358769534)) (.seq (.w4 53833238251766802 640485069364270 40322529774469130 252277937513366782) (.w4 175014185895269838 324797588305550334 340805708941955573 52850824681164390))) (.seq (.seq (.w4 38915073058604574 37789645615733294 633320845542418 323064182311027874) (.w4 324759040806945978 196128026044736590 365288220624752106 233143140929309474)) (.seq (.w4 252133441787075046 32164509757938690 89300064699875438 58055990027029490) (.seq (.w4 39900131605194430 38923774659200166 34586355916801446 78608383395567509) (.w4 214420085616482222 215686770257106890 217375671658682370 219205314843711538)))))) (.seq (.seq (.seq (.seq (.w4 220331244816112586 213153671559190658 212309259513043090 211183381080381598) (.w4 210479719407491258 209776066324666586 211464933364275434 8521483745695806)) (.seq (.w4 33150556905865470 226376333981712422 311670089509835254 227228541411730970) (.w4 227791194992614526 228490480095667558 260859698691122806 261288851823465558))) (.seq (.seq (.w4 54255961945216458 323066961163781518 33567164473877130 36521393262362974) (.w4 42292669873330734 323210589339976138 338972217467929566 207664514371622710)) (.seq (.w4 243130739392452350 113085507605042914 3872409199512310 57633794822046610) (.seq (.w4 44972098140309110 252138909352534650 58055968495306782 195560733859587866) (.w4 384291509672152982 233280017149929518 377534993552185826 376549521962375514))))) (.seq (.seq (.seq (.w4 370778931598960318 347420237553407066 58196929367580430 252423893183567566) (.w4 345584104612366366 175155700796172970 195422118052959698 376263867902662122)) (.seq (.w4 195521749703795154 304638012554681350 15270917298100303 274368056928867422) (.w4 372497168522357082 274510083918079453 40321301199525354 233276452389591682))) (.seq (.seq (.w4 46092066457322562 175297017864586734 192886768702525090 78891347824977598) (.w4 348825525130569182 92259447428547158 10918195907859818 246927992917131542)) (.seq (.w4 300837984216219650 73121073296245826 377532605496235514 258613031479749066) (.seq (.w4 57634322994497330 58618957118637666 107603630412472898 355299586920220278) (.w4 183869906 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2065,2709682612051352357063383751972867981912362853257881821209),(251,37819722579308094636644390620458692755281626316830),(599,1698682350297532136746744214815157668341578640906245010594652505694266),(1249,1000560359652251659778206894512188939234988759682050320757741301304075867469881355),(2307,1489683104646150774594646800569556209928580142005280761380215493877774),(245,318538525635023310439817034012767816114187),(510,190085919595638686293903153057061599733383692439519262),(1555,168385269252992440219813401705802253240202360032198660),(2646,215533128872600217083983956284424843494303957480734731),(1402,259751308138015409947579237301305887634838491278683559286371112844559057028856096529401905156)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233419805442779237 376263867796754082 52536292619004366 73681368728536378) (.w4 171775329485397262 43005720421663726 124493348827235566 300837984337858010)) (.seq (.w4 136872569760318530 53839375924271558 352460086379818 235806776317247502) (.w4 321802291050912770 107596015384201298 58196710278762126 58625060438222706))) (.seq (.seq (.w4 376413517298337378 233138768572783710 377537609320307178 131802850523556302) (.w4 364166288280889022 129698947036712554 133213914941695454 316139961809309346)) (.seq (.w4 12596329515778802 29907796468502078 356840384915505978 353426716040826) (.w4 238766515776586874 140532345949725830 81987290225781190 131239063137231466)))) (.seq (.seq (.seq (.w4 10907453851376490 53411386554778482 19914756460969986 131804658895880198) (.w4 192710173890909042 78885756912732618 179936755314010458 128845813011782622)) (.seq (.w4 246924221829813126 74950660386262674 197112033017399302 309983468867360230) (.w4 76071887422817926 124767573851572010 58621164772462286 355303392260851314))) (.seq (.seq (.w4 308293266106033990 258616853739281414 196545247815998186 131807338848391066) (.w4 376554671628167622 218962996947127214 362057791228548189 379922625900382002)) (.seq (.w4 61997094957158030 258753756075599558 205414067460575134 362093022754972114) (.seq (.w4 175186796212194269 52850859040777509 364023497905898770 161787954273388114) (.w4 127015671290074198 80296726478660002 96195845019076542 53838065796449894)))))) (.seq (.seq (.seq (.seq (.w4 348959832885495078 161778226344536739 316598852134049122 237220254673079754) (.w4 34270697473115074 40602776128520242 233134860072715386 3871262619016190)) (.seq (.w4 252419808731536618 58055990030830578 58337473576379754 304637785058122846) (.w4 195560716549162222 196094225868073642 334607448099333314 161781619075126358))) (.seq (.seq (.w4 46093157677990830 41869404933784498 37930293158421690 175014186028832202) (.w4 80290855248272382 96195845019076542 108862201790663938 34833883484718726)) (.seq (.w4 348964578863415754 161777826895014347 323489122138133858 105205337847833382) (.w4 39618794856948715 36380655772566482 323496604094366734 34844247408575666)))) (.seq (.seq (.seq (.w4 337001261136020718 3873564547550010 260436498224972690 252138909352534650) (.w4 352197336337549342 255513194521105262 233138768706087594 133219524197030378)) (.seq (.w4 301084164547873710 71289132292178758 64811819004143250 124202609768732134) (.w4 252424284025591502 61997095090854914 384294258368513938 140532380285607086))) (.seq (.seq (.w4 218928654503714182 377539795175148462 77204683986151102 218956219645364110) (.w4 133360008342475253 132226227173139578 238762521358180818 205413500577713826)) (.seq (.w4 30193532226182150 92651690791212494 322502778607700990 47643709410184158) (.seq (.w4 278873006401324366 48068533274346330 38913926268126774 259457481887777918) (.w4 310685292294642890 242709360081439458 100136954363321078 196400537476865022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140387536623704742 233842469046000358 322545788544816846 65515377531881461) (.w4 12466724722775394 293235875090470346 100136954323470594 233842378559007254)) (.seq (.w4 293269135314062926 191201466768364805 55384163803399498 252132939159643258) (.w4 230750680694856706 38919402586052302 353551153305014 40039817598141562))) (.seq (.seq (.w4 92571317769274710 43564237735797269 196261577973375146 195838712689789510) (.w4 101262416100139150 245799438621017310 259879707200520198 40322516867030246)) (.seq (.w4 242849943050591166 44973326421397110 205413500694369742 81989708239543302) (.w4 58197157007002602 60307820051111234 295620853139572766 100142048384590290)))) (.seq (.seq (.seq (.w4 242285073144415970 110699713655513231 183181156368584170 175016363349707010) (.w4 252418954093595422 92574015233922486 360325983934816381 161780571279786842)) (.seq (.w4 50877974378781450 317972663051163086 12456674339134514 284509004063637506) (.w4 252136551301319226 42152606528642050 313606481001780670 88174718722705930))) (.seq (.seq (.w4 68048918773827574 267795959183250786 318420248883824177 82691445612151238) (.w4 343336604097513094 196260156275108302 44973322189481370 107320038086089202)) (.seq (.w4 119699439395079846 59188538677200502 57633970792105650 100142048384590034) (.seq (.w4 196400717666780898 348965996345623450 12456064682994127 196403127192982842) (.w4 26114901426410850 346994112281379170 79316142575525306 196406576145304078)))))) (.seq (.seq (.seq (.seq (.w4 110975437541413878 253962204585172411 285636089497714690 58760510830347098) (.w4 260297074995037318 296471020605871558 103241425534525610 92540875116849614)) (.seq (.w4 242702986500310438 252136551301716726 233700593082768386 331655594524482038) (.w4 99011324945303778 379078231175924714 179794097851538086 295620853139578970))) (.seq (.seq (.w4 304637814977012686 61997919557846706 71853881942019990 29068168207509182) (.w4 76358226749806 131240862663772046 343338712865776450 249745869545741518)) (.seq (.w4 58198226414805134 242710820493002342 252134266325896822 230469119907661538) (.seq (.w4 252418954087832050 71853881773728718 293272391015541226 130261421126002997) (.w4 69596789407714078 29493388100961902 128853363406868070 370773413475582534))))) (.seq (.seq (.seq (.w4 242283870526837614 98869853040968147 196262252282978454 132226252767166930) (.w4 140388700685799030 242288633794469082 291362286988761846 307020615573505846)) (.seq (.w4 101686681662590478 140388700796816354 195842208856081994 119278136424110822) (.w4 59746184211931262 42154741185578606 60312007569900942 102530247538708374))) (.seq (.seq (.w4 276025263659357630 57915286847168590 183173704520900882 46514240447520486) (.w4 36521393277437054 104921878818789934 245239074312358754 205413496348156046)) (.seq (.w4 240039354940589794 73118466113741266 252142693114383134 196400537476996098) (.seq (.w4 71853881773730282 634471122970302 53269364878672930 103375754725233142) (.w4 343338781734407826 372181282463357578 293271665188741382 0))))))))
def a4 : List (Nat × Nat) := [(1950,99971631465339772186304759778907899250234322455946141815599877046571884822532),(1244,9736188032018920013967331515572320),(2377,837505195689226272686991414033719845537989821606407115143939165313999004460875856),(510,20554664029423587350347931974425593168977090576414),(1555,2620630237229700331514969680358993499943690270),(2616,104501643082756602515188631928358121657308172808621266528614441007),(658,975558715858461780393117991051),(787,329433379000634364956700461864444841050257),(2291,190085919595622349749284561147941320793127488772898846),(2083,81235557288517076603066902713535145817600459947285530208461037709677600391732392501344703886582487650105430845580783263110184964)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 175011041953259661 312796629394725890 131810066024303594 38921094794125778) (.w4 293272390957471158 84656178453487357 331935201175472422 196121652158736162)) (.seq (.w4 74945321892521982 131240862669016562 343338781606348398 58618927225707734) (.w4 73120922990748882 196400537592336278 107321880666515946 242711095412590182))) (.seq (.seq (.w4 40321301201363918 195562439016389250 242285575698583202 18797058603976698) (.w4 318841679885835642 183174778326819346 347412351993448714 255657453983310270)) (.seq (.w4 100140712343437778 304636470821717246 230746145382013470 11188937451700226) (.w4 352941380665854 293233693298852986 140387876052870094 175011089188854786)))) (.seq (.seq (.seq (.w4 71850462920776422 371723392880945606 371908088140205646 133071120254962550) (.w4 352391370047954 293233693298852986 73118466113743338 196406864079163286)) (.seq (.w4 308287227144512774 322507361521045154 132225063116281270 191192678987899023) (.w4 33854566547916298 327005141193926622 289854735049497022 323916252529107010))) (.seq (.seq (.w4 175007146254215514 9787223532706814 53411386540753206 348964587564635594) (.w4 79448659555555775 370634651753186106 72273637551314006 103379147826859506)) (.seq (.w4 196268114864443026 34130612919935798 297460039683605494 325173968992672862) (.seq (.w4 309983468819519178 130256580697071758 376265959415944046 377534306181913606) (.w4 107314776851159938 304630316069095014 242285554361113330 37339568749348858)))))) (.seq (.seq (.seq (.seq (.w4 286472293615863342 196263364623139026 317578147627077326 259316740386661174) (.w4 325184006608061342 130259952427669194 252420384187421550 242285554097003038)) (.seq (.w4 361489175178487486 347412351993451606 255657453983310270 132789666701844742) (.w4 55381127356810570 196260156282578042 252134266483843538 196400352740705534))) (.seq (.seq (.w4 48063082781804086 233842623352078350 242284927177661442 191194496033921471) (.w4 19600314230702942 196120308068974950 313357796818231566 128571798189179710)) (.seq (.w4 192602691045887018 113086121763606082 81843786886351922 128846946613007446) (.w4 101271225055255314 255940389249157942 245805825459166310 103234313135268102)))) (.seq (.seq (.seq (.w4 55943553416629958 351850182017534 233842623351948406 242711095161727314) (.w4 252420384187421550 195566261502412030 242285562773445506 29493182058109375)) (.seq (.w4 313388608816350410 55240050454103369 125222552741157886 71430110135126369) (.w4 335451623989248862 130261897791214946 242285575658345934 50323889320921535))) (.seq (.seq (.w4 85818705987178178 179802726440831421 192601600087892474 129690491047187718) (.w4 313357607802970630 196263364700081282 72272151346481534 243550293197786162)) (.seq (.w4 131240862772566818 317153706032440130 259316740308805150 47922817793590914) (.seq (.w4 3871228019802678 70375424598278 310402795080327802 195843291293753674) (.w4 107316039397744782 308287227105970458 242709360081445562 100136954363317878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44973330903797654 322510131842848206 71853881773728210 68339373321594558) (.w4 30189116997047610 333591981510037098 307300896549310030 41598156562663871)) (.seq (.w4 19923036878871606 110836361993980350 57499194892420710 325181764634083438) (.w4 252136551406573258 377529684990303234 266771910165206454 335132732535284178))) (.seq (.seq (.w4 372047347241157046 183171707333321142 55953466221864926 36380655772566690) (.w4 233704059299103758 100140712414086598 377534306181913598 126315896743077126)) (.seq (.w4 304634434901313134 242285571364821750 65515479569245886 192605087590976058) (.w4 310398250749599586 281686089386370094 19914975461317678 20759245798841878)))) (.seq (.seq (.seq (.w4 44973326493225838 92158519994160590 192609889611747829 364166998085147066) (.w4 46097504046350886 63826252875341779 333939159844979286 10907763095314385)) (.seq (.w4 299850691491463174 252422608890833350 319799506015032174 281722639843270470) (.w4 179794604592662293 281404610156896070 333908438045360586 69738236706752202))) (.seq (.seq (.w4 255509028274767478 140389619817849882 252420384257157574 72131963727054078) (.w4 127585944405870190 92158520097707454 290140968739869173 290978637962745186)) (.seq (.w4 69738455832664946 333907488690210422 278313973179556278 352168028602606) (.seq (.w4 10907694408859662 71483322073366 313922164292919618 229620245475432946) (.w4 133071120090729018 133354755526692358 314762659148139334 72131074585993862)))))) (.seq (.seq (.seq (.seq (.w4 102530462410671726 333481329344581262 304632287213855694 130259956664969706) (.w4 140388700571767662 195562439033432518 196444998810278630 79519178893581)) (.seq (.w4 3877984144925386 14400251500627182 179797976098603750 76915737058150694) (.w4 132932336809478718 286475115386962746 353477969774038 284361506161885190))) (.seq (.seq (.w4 239329689030956478 14468067858127502 29346182309811461 23119984144879206) (.w4 288170107199488690 128282605107086058 175018360404120930 179799440893745694)) (.seq (.w4 24137185951387143 26249889086119934 50739826687808866 253827114767289862) (.seq (.w4 49610688627547766 30611544074420514 211116982075954 53832091443855378) (.w4 53411524001203698 179796962592228822 14429524618585362 328981182845229706))))) (.seq (.seq (.seq (.w4 140392823702618322 3874346351401986 196268269599655150 158018356025167522) (.w4 309139541839775045 33854425075057351 382877722321421750 179794604655189950)) (.seq (.w4 353426439603334 140395684342858874 161783732431297534 49469560025977942) (.w4 47922156593807362 195560081150640134 126176644099843774 14434962312334926))) (.seq (.seq (.w4 39478057379371658 70375229556206 322504775946281590 124488297932854726) (.w4 103379147930275534 343338781847391890 131810203686610282 100138698183089026)) (.seq (.w4 3879757899176958 304636470633112602 58479512428808426 339535167145576058) (.seq (.w4 58198234991232622 252418954108012146 140387876052863918 242285554251934150) (.w4 158023664773957626 341259059833021921 0 0))))))))
def a5 : List (Nat × Nat) := [(2644,13252128176875142930442924599897683813157826008112008328162220852541652996),(1647,63665085116999667019671737683809438911955448767950476171906571475180261347282394880213056),(2226,386140061896777534654047527637814859247380681040568324),(889,157164468164012155178098316816351336466125289866799382148818477070),(609,5464006561503542173429931162191973838095974464),(2083,1617790990357942648224012278157387338040802829948427005783212969811998),(623,1819920647228227729799369583485872936662234478386866484577016394104846),(369,54510159047197449560628319397184154060523652221190856790590369793456212525060),(2551,7342811670848297205675249289781293),(2372,36539860483031018394112837837118377398575875612688),(2036,230710114660567292743171383076374707309220470826819497485019381683672238548036158035570867950052289216516),(2001,275393495265252608575333593475512235318706288810336290),(1395,23203847606887493865879463030754443160991920816158),(2291,103678839931299186525413198864455925600416999230860772862771421188),(896,39097800558792878254251435534554270569757468360733),(177,511846826247684107099969587593041173725269),(1122,175868431667667326160999115095276397159632903547895812),(2424,37819198552630811092211769128020188523671964876854)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129831246006134393 341263608152394670 781797911634989 43136661056071582) (.w4 175012656751510094 44410380834905086 325843856440364686 42152421822104430)) (.seq (.w4 333908438085862306 15843380630456010 192605242264981198 340243381731134434) (.w4 248060215021734754 195837570255756702 123781728518743474 69738709049871502))) (.seq (.seq (.w4 58196710278760046 58055968495306346 310545065572771078 304632558057756366) (.w4 130259956664969706 140388700571767662 252420384328985030 133210225534768566)) (.seq (.w4 310583101982444462 381056926929857213 247771404186884838 360616379599752666) (.w4 107314093935232690 158016071146212322 381328548995866229 11188937629045614)))) (.seq (.seq (.seq (.w4 242282401734136310 344176678314223159 384990214926434518 131240862772564470) (.w4 304630101136052618 131100181021788190 238762379503280746 233841304994385570)) (.seq (.w4 290247635543200622 310653325615628502 247775673374021710 19492535304758755) (.w4 189366222701396518 129690491094108626 318841061359951218 344179405650467222))) (.seq (.seq (.w4 127730589003649526 346573669323186998 58058094503726526 310686868283919338) (.w4 303642890153698514 341228217729622282 344179405521620270 244398081152717302)) (.seq (.w4 131240858346134310 130259956664967634 105205556868745246 20064551878204290) (.seq (.w4 352348389966110 252275970336162938 195837570271615478 376267669034052286) (.w4 377530505319617974 360931478971785483 99151542750356482 107456360210695806)))))) (.seq (.seq (.seq (.seq (.w4 61997855354594846 73120536392702630 195843776467110686 107322811446565606) (.w4 308294734687969918 377537609046500614 73119093283822322 247775742166502174)) (.seq (.w4 124206821808377506 183170474938405258 61011567593198070 384993376120146210) (.w4 131098200911446526 304630316070673026 140387876032948714 242285554295712198))) (.seq (.seq (.w4 233841330627217402 124775398450897530 11330791608199747 196123524746125006) (.w4 346569864059628118 92686028070522286 380630513780196590 276060515618983466)) (.seq (.w4 59887252412894654 81982861939253338 61996639644616490 266775951812658790) (.w4 243552213180555474 103234076688587558 195566261603208850 140388700571767662)))) (.seq (.seq (.seq (.w4 133210225659550438 310544296952925102 128566054699772606 68196188974941854) (.w4 260155087676050142 248057874384493790 77620223194243282 58759660278449826)) (.seq (.w4 107878559790859902 124767049849703414 105204328482937590 29071532253415075) (.w4 161783620650075198 241437229363694330 66785927739148274 133352560641252282))) (.seq (.seq (.w4 107041337760093174 64255556421093382 59182083188132842 57633841932732022) (.w4 268184305888337218 73118466113739506 105208666462554910 102248900440073918)) (.seq (.w4 291125650167106966 61997850833782558 100136954426366694 291154680025516974) (.seq (.w4 59042488168948357 333485529633588846 307024317743046738 124488297964831918) (.w4 242711095249669578 105204328482937590 140387510979855598 78328719993051878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61997850833782558 263821512280840870 107456360210695806 183171707440532450) (.w4 18086002100084454 309981514354327566 195837570333478542 233847085861766818)) (.seq (.w4 310544275509680626 252138909300362158 195560080929655582 242286997291077526) (.w4 377537609320302586 121669681537722046 143765524115425282 52856803275640422))) (.seq (.seq (.w4 103798564448575110 242005487957511114 233136110012799706 40321301201361382) (.w4 140431478520483474 142920686866604369 303361771738302394 13725862932713626)) (.seq (.w4 17100530411569538 366832789549817642 241864759158708950 233279501779669050) (.w4 147426906586943714 96055325628278462 195524897904335838 37234942163091762)))) (.seq (.seq (.seq (.w4 20056314008902466 352992641351998 7107425703887994 40602784752015918) (.w4 348965996304865762 237635715093140919 128847646820077662 73120458988000110)) (.seq (.w4 233423048309673706 235806892247810098 238762388093469714 152073970917382630) (.w4 348963273276201702 142920970551201687 303361853341501030 47076876752457882))) (.seq (.seq (.w4 129830661617943902 323627544592327550 152775210396229254 133352603573881734) (.w4 146163374452710110 233138772788971550 53839483223742950 40321301203321150)) (.seq (.w4 633535599018162 348963273276195970 128848669158577591 129833620823279230) (.seq (.w4 258472281082498014 84796129962530255 142928078522615682 6126644428744138) (.w4 13581586506518702 366836178272846158 240309856235757354 233417584986364634)))))) (.seq (.seq (.seq (.seq (.w4 242284227133118946 366878097278960050 71004766789372365 96055326603413274) (.w4 196410359952124074 323770979280553890 242005445020942770 376265774732352226)) (.seq (.w4 233423048199838906 131805118393946338 150941173162508466 90569239347832510) (.w4 89724205469862342 366273700843299822 196401641120138946 270150215381226934))) (.seq (.seq (.w4 38921090491945198 153053391091082210 134341425431124702 325174084986546630) (.w4 40039817819658730 37647825753801274 36669311971819530 131807944294596626)) (.seq (.w4 252135670929366018 242284227132985574 147391620308733586 15841495098785874) (.seq (.w4 58481032870822106 175157813779827262 240313296604695670 242284227156576286) (.w4 121670115378695086 251007558974768942 127019515406651546 53273097176682574))))) (.seq (.seq (.seq (.w4 52856296630722394 152915943422362822 133352560641254886 53839783955339990) (.w4 44403908084565286 242284227057877982 283520056663975614 64960231568248926)) (.seq (.w4 58476909934616486 129833148459192514 237217518726745054 152490423727621058) (.w4 131241992219200986 376265774732352174 3871262570519726 1766921845679130))) (.seq (.seq (.w4 40321301169898446 40602784752015918 233280085800589954 233136294702551098) (.w4 140431478603583714 142920686866604369 303361763147188154 143763672925671578)) (.seq (.w4 129690310676645214 53279015671374718 152775210396222942 241720705848774122) (.seq (.w4 146163374452710110 152073975293352426 55943493121284838 5981534418698250) (.w4 153053257685074122 117024446 0 0))))))))
def a6 : List (Nat × Nat) := [(1122,1569456541305311833636790625288476672068818329683019047008),(2445,703197095033161366305360814085),(2424,815635071524782747380229992928332181368156764462368792749880711036933),(2704,43847892794373278937494416101912805549152010289248),(510,2509114259410039395966311383450223953991696414),(1243,633898145311130322392965062796),(886,109438859826901960458392450568605752188062068421546154337580990475),(997,1440714193591844662880496487759768753128399751310307876894),(892,2962275063175092119979683751590012702976354309478535488740747596398499221768897031436013026762758)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 323770549838090229 81139661029310950 69598186561015374 107456360210695806) (.w4 234965890523270106 323204829785168410 241721307069095758 258327759647873710)) (.seq (.w4 3871262564883634 235806892247810558 238762388093469714 146163000800251554) (.w4 152073970923019262 250973960766692070 364158292041600538 129833148499427778))) (.seq (.seq (.w4 64952569447647214 34834313016312770 152492356531193070 125611418961387878) (.w4 20056211149229974 351863049880526 131807944294335618 73120506327276206)) (.seq (.w4 252279642661261034 3871262547057122 242284227133252634 348963247520291846) (.w4 281830752771411863 129834832246677398 327427946496990486 242002180807396230)))) (.seq (.seq (.seq (.w4 258748103712905946 252138613005294310 72272194286722050 150908940826119278) (.w4 372887641264425414 128849197425958674 103805079853539078 242568450897022638)) (.seq (.w4 16115810367374226 242284227133252634 89302396826754054 292949752892820662) (.w4 345584216277978254 34519037956267146 103798551291561138 233423047989199954))) (.seq (.seq (.w4 152071501311187974 262169405947845350 261987501389844573 103797907318973250) (.w4 258472281018009630 252419808871383954 107595787721838650 153062564979738230)) (.seq (.w4 235806776283825314 233136294702554394 103839731631198434 131379972536340729) (.seq (.w4 34833819295351958 493854763716846 73121124796793870 233139344135232686) (.w4 44825008182729190 152073979674034634 146160526899223270 345584216277978098)))))) (.seq (.seq (.seq (.seq (.w4 1309822542614782 2041812469883234 633320965869082 41870667717871534) (.w4 327013516671127542 242005445108761786 233139348424298554 3874921671891430)) (.seq (.w4 36490582563946954 34560547636051982 125331387009926322 131382514995106042) (.w4 153060018218404826 258335142596380702 233279501797104818 233423047962854290))) (.seq (.seq (.w4 146163584906498274 58198235002376422 348962886928763918 283519602352361727) (.w4 285063789243466294 42574153372476250 152915934816045630 175157796566142610)) (.seq (.w4 153055229354647862 58196929367574534 249882724183900618 32158634331547230) (.w4 233420239267898394 252138909352530146 242286988819242162 151930763822827550)))) (.seq (.seq (.seq (.w4 71853873226911466 348970123910523334 379787506468825579 331227978872957483) (.w4 81144037707554830 232854141057048582 197954374988274422 318814472243715054)) (.seq (.w4 79421237090648138 290836495855721386 232857272040497158 183457357065427842) (.w4 129697967753108462 290873127726287058 132788068966408201 192881649086537739))) (.seq (.seq (.w4 276762686841491046 59044202031685642 128845812955812862 288447510488227578) (.w4 327003779987870814 357884743320342 103379147930275534 317153160812629650)) (.seq (.w4 287182131714926110 247772370762407082 251857417177733590 242844767659693238) (.seq (.w4 9792738166770462 286330422249324854 107595787754869622 58198445449088522) (.w4 57635577149195890 57916429561169506 58479512657004138 250730099952780922))))))) (.seq (.seq (.seq (.seq (.seq (.w4 152211560275582514 198095112476629746 348970192697891822 192882813343141387) (.w4 319689166934578498 44689502239139206 59048186595092158 21045853166700234)) (.seq (.w4 197526454625308238 39201233994321386 357880334321206 44685262896565966) (.w4 235815267723316194 266771910035054562 232857276396801546 253405572517010418))) (.seq (.seq (.w4 140670175548478646 286330422249335238 62561097136804726 101825344553289734) (.w4 101130088131659366 205273424333702782 129978181067807702 232574697655046374)) (.seq (.w4 348970192697891822 50746101786253783 335418665485799106 383450653834677550) (.w4 162098424601056766 59045164130570637 288731785833941038 249177112675025494)))) (.seq (.seq (.seq (.w4 39625778593205930 40326888904000558 287182131700241910 317155952369798610) (.w4 243552264738905502 102530415148079906 251716104069122934 186555274139343862)) (.seq (.w4 10907453941030870 286330422252471582 109847587568554870 339535218767890162) (.w4 58479512657009110 242705765324359290 58198234991232622 152215245378487922))) (.seq (.seq (.w4 140669351063262674 251575370944686534 286798466621188586 321380095570157537) (.w4 336999985464020622 197533816195714018 101130088294852018 57915261060058098)) (.seq (.w4 57774519233873526 242710536872986226 175294539906353182 271979489208243382) (.seq (.w4 232576424241862346 232998563690778222 348970085325810154 375313774037740011) (.w4 128853702555930514 125900113980362594 141659405424201514 100980923970558694)))))) (.seq (.seq (.seq (.seq (.w4 139794621826541210 129831258655754534 279584811126427206 20056734934967290) (.w4 252842184279916554 56648189958101478 128847419248385803 138142377103134562)) (.seq (.w4 129693849974023062 42996928386892442 142645607086235126 258749877627456386) (.w4 53839204150090894 47218657851671846 252842184279654402 242283909305536162))) (.seq (.seq (.w4 348962843698466622 68049331176381875 378382489297161834 20062765176917870) (.w4 238762379503272054 4191130141924370 129412387613246145 94509185623461754)) (.seq (.w4 91136678501486482 138138073459796178 4155687968637518 142357320487734766) (.seq (.w4 493193265748446 74803205606670346 95493111102900338 58196710278503042) (.w4 101127554281577490 347698233580653358 137293532451252910 73261754930896058))))) (.seq (.seq (.seq (.w4 233279510503821098 131812140665475002 9781588647510739 260434724351578002) (.w4 277749584487982814 102811868761760322 134760150386413198 377532480847155006)) (.seq (.w4 348970085104032234 125048542005727003 100983505193470894 131804809254470354) (.w4 257205643607478006 376265843451960498 359518141348948458 89309329069903762))) (.seq (.seq (.w4 58199308811836918 251153721164500950 108583041864109562 352340303089438490) (.w4 349250623984441038 233138768392563370 258331509060868586 134760313493854950)) (.seq (.w4 377539795239505774 359760981248647634 373030659353283078 185567916974216910) (.seq (.w4 373068785815459446 94896403767306225 194994425187470690 136028613080851350) (.w4 16544856242717534 5431 0 0))))))))
def a7 : List (Nat × Nat) := [(2698,62266763989547715668738078),(2353,26310196395581081187009759986394561574061199196171),(2049,8196590480751441387007740400352482737089796810613692382928337049233728108835140796460),(2066,39098335825675645308911357455441048119577730555915),(2050,46042877105269077646948227231823527171532531212425),(2682,4564052250152670960147059528171550),(2666,181107915360904343085492866671570895176243482463043614),(180,2509134678678203644893187311012081949861216286),(2650,12203140248181141068632038425782020755850949538836045925087408221980065839),(966,8965451513505429931162443799683130),(1357,1321540842038064450301420633564748671002912613539603095416616849698502918843160616320046307265403201446119056011354554378)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46091538192471349 324618303303648378 258468419818695170 44270828640738486) (.w4 191094040957361122 194150159146493937 131810697483069290 131104858351016678)) (.seq (.w4 252843786383333918 191061947984484046 131806926680168934 355046849632477270) (.w4 30189752486927713 355156693541919834 44272774360145278 235390843183245674))) (.seq (.seq (.w4 373069644808523406 195135321564981233 280841660176997874 233420243385915086) (.w4 202879323762529442 373068785918355818 186409597286950897 16959226279143275)) (.seq (.w4 17954863847112918 252842184279916554 179236310520104142 268045208979051578) (.w4 127022921539720414 347414422123389610 321945614135789346 64812338644585730)))) (.seq (.seq (.seq (.w4 100699448940890778 347700853474396982 376265676099103406 25405360890782162) (.w4 242287482623830506 373070546869886086 101409913876842301 242291318230688426)) (.seq (.w4 114773403165498502 258749714489353746 361493800837029038 179266104558158414) (.w4 347418798732674861 179234832931817134 202732354448725622 364589231949156902))) (.seq (.seq (.w4 304630165729380066 242287482623821866 355056148359355566 15270917322646413) (.w4 164316680738242638 17246008628188842 19492526835302794 45672658822303302)) (.seq (.w4 298012943808398618 30330159249032642 355721288518140762 44270265986787118) (.seq (.w4 13159562951070758 70375203079454 308575419579572846 247634734181587430) (.w4 109853003570289538 58055990020869230 58618957118645890 181526825217236062)))))) (.seq (.seq (.seq (.seq (.w4 128563702355666089 73712419275314 179232629645320726 181060129576518470) (.w4 202738534769693830 247775905413534246 111960024434282146 255510681837309070)) (.seq (.w4 276910926661393550 70834759336438 42995407946720282 233420243632987862) (.w4 204285487485097006 127161859278313142 296608188827109154 242287482623829690))) (.seq (.seq (.w4 64811367935450286 257205557536556662 372467708409915070 179622167159575102) (.w4 30194142227930382 44265378540234390 257205656389491586 195034093613817014)) (.seq (.w4 204566962635609513 46093230572377510 70375195738422 308575419625841690) (.seq (.w4 376268798538357222 194896886489747106 233553864334057949 30189542346795650) (.w4 233844108626724246 50314539325135346 202597788683797338 194857243975554690))))) (.seq (.seq (.seq (.w4 181483459035077598 242283608724285894 58198402543454002 57493022853105266) (.w4 255510699017701458 19743972500905102 283657487980889646 232011004465578822)) (.seq (.w4 263641756244056522 174585775622128442 254672261377632458 177827239214253290) (.w4 238203630192366018 181488011574712778 125891455062050822 352062624758173174))) (.seq (.seq (.w4 246790712991229802 376273406918855530 25405360890782162 373032562164181482) (.w4 90294078120765118 373558404629072426 194148286470751026 58202289506552298)) (.seq (.w4 63971379805099142 100981130082199186 58485314904205434 103522887701046938) (.seq (.w4 376272509289827174 377529087823258066 258331053903384226 128564216708049258) (.w4 128848033212467658 91560948512134202 372463075128054962 188805098086532710))))))) (.seq (.seq (.seq (.seq (.seq (.w4 2744679533314550 246790721405257314 74197824770530 353754519864026138) (.w4 363323243163756310 355015590918692290 131247004698487146 131812179118196778)) (.seq (.w4 373070546868837094 337420295206937401 61857414229467042 96055120450750270) (.w4 341927069092220090 258748116578928910 61897198452284134 89159894197275093))) (.seq (.seq (.w4 91551915938219630 242146229842022606 233283934286677923 88320382560019259) (.w4 94762349389486814 69463908629546754 89158957716146834 131381686263155170)) (.seq (.w4 91551980379506594 373730012078117070 68754663258784582 56648189849576250) (.w4 147846056572293438 148837227715169938 146585488051999054 57915599406862666)))) (.seq (.seq (.seq (.w4 60871740470265778 242005487952404162 10946181886156227 53411562605577769) (.w4 151367766814426434 71428237532924466 242001948879163718 186446744427764442)) (.seq (.w4 55100356683040297 151367178106250966 44267629114362846 107453405363897930) (.w4 57916974798276626 104077157252401834 103656344989272990 172898472152862722))) (.seq (.seq (.w4 73539342951852486 258472281128633042 154323412796513090 172942572772465382) (.w4 43418037116148701 90005547393555570 89582106512002662 58478219620976346)) (.seq (.w4 2747565838500342 91554136465670146 325178586146348758 132934793398257042) (.seq (.w4 131245217786696498 131812179118196778 245523938152487598 233138772800377166) (.w4 242290970158242278 86351534196631230 366973926592285026 321095476756555394)))))) (.seq (.seq (.seq (.seq (.w4 72130563492881478 58478193879353422 89019190919497318 90293108531859094) (.w4 131808219275659818 242146229856181382 242284295780503686 272364323621769286)) (.seq (.w4 15137511319471662 20760100298883930 61854231503504618 240313283672084586) (.w4 233276860302561414 103516823104983330 63967355565934499 95914589131841006))) (.seq (.seq (.w4 366272811785062014 258331556242073254 348152142885621230 88315683896625637) (.w4 151365962712688850 104394813204404958 127158105348449937 220853922630646)) (.seq (.w4 272968435369709206 15833051429543002 258756680929320902 233279501779672238) (.seq (.w4 51165260378082890 10176073855598806 305479091540132974 127026146739294182) (.w4 73683735316205734 150667467836557986 74663567646721670 107737839513962558))))) (.seq (.seq (.seq (.w4 327435514392413814 257205153996539946 80858087370988726 46524435512920606) (.w4 234405444419266322 287633923573745210 112670965961919733 113226893787864334)) (.seq (.w4 98589958589581438 95492153282594422 71011217686858398 247770592429546462) (.w4 257205643607481530 80857516264332466 95744337682704038 251008194612890622))) (.seq (.seq (.w4 287598790618319274 21050186690137750 131239269118975062 245523882215283582) (.w4 144190030254117154 155305169252191102 80856871806510758 73539166912710562)) (.seq (.w4 149928399606059342 143203905792836394 277187231728995582 56789636096396554) (.seq (.w4 327999567901166130 131808219418403930 258613022799633594 233136122814208730) (.w4 125474864798702054 366559160717643778 350932438483144870 133401970))))))))
def a8 : List (Nat × Nat) := [(2731,41875590757584324938340385171551961233),(2482,329433378736881324277173934066850597699600),(1273,3163259387058390413513524295478777641485486112522692214813),(2650,12756511440499327156777201613439351063398118392036228388618270),(439,2687559699236866062394108378497287620261920784),(2254,8738510348419284676993395554935692426867377770786072880848930),(2522,133594973892918463138259002),(1904,60755643658058274918523025),(77,149915694021327166648098989),(1228,12756615657679359963025524770675589000829442856166561809956894),(488,7013026996217389495624088242279538788587484582779781908323762760720056336),(2473,344405803084286136247070958719323597840400),(741,23386847561461717256600839521667640617932708905018),(2043,12756407158209943701063824923136311735440093114094566829735962),(1783,6071310924480514076827125560668101133854210969460099021218660316327432089868546932752),(1813,7013026993337254327641993290809822277657631727140966732409851067251556368),(2526,213915036847720102814004226694951164936843568320772749429754730427742435016367796419181915115197615407110),(1017,4239088213771157106157810955349006974978643713603079219878298923273422757255126119211711590514700)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121528880731983845 57915252481658562 64811595566092614 347418266096305966) (.w4 272964239444878238 258748116479714170 133071768673655982 30189542104305134)) (.seq (.w4 7252522592964942 319587045612781646 355434260094456133 258748116521258526) (.w4 155305169242627246 325459983894783654 150668107871070071 269585543100697002))) (.seq (.seq (.w4 355434513318480546 131388197122548770 19915318874417018 7248064411271282) (.w4 325173968992666050 255236852106863214 155305169264509786 80857056546858662)) (.seq (.w4 125470629951506338 233420239267894066 148834650755764294 131247004698487146) (.w4 131812179118196778 347668165819308774 61997941032298290 108167503715699370)))) (.seq (.seq (.seq (.w4 91975210973334510 258475781273357794 25405361052261550 117589454297082346) (.w4 250590930162485942 68058048824184438 297424972431039142 64531413606277942)) (.seq (.w4 107738049942295347 245799915641054650 172897763327418574 293091886236769062) (.w4 246088794963249954 314585570154317866 68049515610180994 363884608257201522))) (.seq (.seq (.w4 130260192957634250 131808219365317098 104397407313268998 46489433939711693) (.w4 289857535299487022 19492608383721262 297178083937422878 19774577316138630)) (.seq (.w4 29495535434012362 102530415071663078 304626927149979154 131808219256920914) (.seq (.w4 186971104211308806 348964712154072650 71567080951946475 96477324303862674) (.w4 245242991473264354 250589362565356670 131245217859047030 296154650099391358)))))) (.seq (.seq (.seq (.seq (.w4 57633537043664186 64670845321676398 77062852544370766 247777644929812194) (.w4 200345911421112582 79417809886319810 19034868852001278 493197566746878)) (.seq (.w4 47362088335640122 91834052451305682 193172332476171670 130817258564288626) (.w4 297456479270540854 303643087601339338 57634443230516018 244398081173823694))) (.seq (.seq (.w4 100137851944770342 183875996232652306 304632403188849898 44266619523111762) (.w4 247635172115158574 183846293249005118 378376669505199366 71570907895241418)) (.seq (.w4 80292942630168790 233274163256825550 257909365425248746 337145554860051126) (.seq (.w4 44269888020876134 73542847699686974 176138672683552418 247635172115158574) (.w4 96479136828000163 250590887178872234 247775905473695350 123506162479630902))))) (.seq (.seq (.seq (.w4 102534723127415602 91979737748540190 373029392316698082 246088795196431234) (.w4 373071418531317802 62003399955130161 73547065399126106 108580748302419762)) (.seq (.w4 125893163669628510 234690577740173630 20769205831672634 28925034969237066) (.w4 345163309456884142 147855256595268818 155736366800510658 258327665162396114))) (.seq (.seq (.w4 89299914434747118 111959852482366646 245523933855944010 233279501698797702) (.w4 113091512093577506 257067568874325622 295201500095156558 17636380409666270)) (.seq (.w4 15137511553959470 127158487814964058 3448702012688162 240313773551067042) (.seq (.w4 154325775026425990 71011216742912002 155310980333381266 125470630112994878) (.w4 73544277785250986 257064906119126202 64812527763791026 114493230336903658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 108580748340431010 125048519463904862 107604901706927022 258474943757878902) (.w4 114105163088207022 314903306386475905 107460573577414254 365286347995816142)) (.seq (.w4 81566911817385574 304632390368430882 153335737805773650 234721013063292618) (.w4 320534588549698565 332777775097774918 53411953490068958 76263707706654))) (.seq (.seq (.w4 269874040558919642 304628185669511318 233418499731687466 44265975426783714) (.w4 20764889163826762 338236125579515074 251157409513048618 301395226473734970)) (.seq (.w4 104219196157666590 58196718868432830 352197336337024634 43418148932492382) (.w4 153337498849321426 198798825696334734 200200806083921130 377003341159114223)))) (.seq (.seq (.seq (.w4 3596041107349921 364587749996568198 193163124385849114 64109909627316698) (.w4 127863145707545826 153335737912730066 61998735608845506 251435187487180462)) (.seq (.w4 205414600089869326 176139080779766250 332256675191396838 106618712914733529) (.w4 76782455407709126 73542847501240206 60167168323160314 280139669280558039))) (.seq (.seq (.w4 106614542299899606 304632562359276042 205272745838579974 56652544968301034) (.w4 183879595217589822 96204525190292707 57634451825298322 352197336336762486)) (.seq (.w4 341645864666733662 198798825696336398 153335737805773650 373028194143245886) (.seq (.w4 341686920301314770 307441642711621525 131665772277596514 297452691051974214) (.w4 367828157042329246 153342790105106318 186971104165434254 332256675192833610)))))) (.seq (.seq (.seq (.seq (.w4 53419070208420433 50314114061640390 56656977513218906 180359023410086726) (.w4 291398926168561198 72277103690456742 61996669714368166 162483189149542934)) (.seq (.w4 295627136866393510 102530415148079882 200209503339875102 73539342951850450) (.w4 114073848372072710 376273196391410026 257770242914428399 112943619192982714))) (.seq (.seq (.w4 365285909915700014 199779924960551602 153335737912730066 112983085635933898) (.w4 30335034117002569 20060596109124502 362828398791306 46094321396680590)) (.seq (.w4 238761151322195066 20769936012290562 233277762243338706 251435187490063594) (.seq (.w4 312409163171306514 64109213850208053 32310069628741774 364158738637595162) (.w4 251147398954690386 252842012703392602 354493198383651854 80152939871280253))))) (.seq (.seq (.seq (.w4 47359872132490467 191760933180474958 365990641015259854 57916386577943166) (.w4 354448006688482530 106614542299897590 312372466854726174 251294458652859410)) (.seq (.w4 73542847699687118 102671826882597126 233419388864371170 200341165537170962) (.w4 94754768871691458 17636075326736902 15137511553959470 20767483463533402))) (.seq (.seq (.w4 311950254354661474 256645957662869254 95211846582470818 57635882038659298) (.w4 255517927663404658 233278651263945686 103518489477978602 341644082042047334)) (.seq (.w4 73542847699686974 114073109637697798 376273196391410026 122797489733936623) (.seq (.w4 97041953637606734 72411651868919430 67774628059516618 62005637904271338) (.w4 338272880625493811 96760109274834254 69457122448182718 315197054))))))))
def a9 : List (Nat × Nat) := [(2082,348487363656866329648844073208286179754061),(2671,22107899817523495861248117400037401298536476966942),(1228,27118648953411218036976992449582765670514389924699963862909024),(741,435426206381971788856231412375453213185176913837380519352553126090249519604539422),(2532,98738409458202843283835939193177779837649959787785877162253590532),(1555,2119556333578772533407983626730700991539611286984157881726909789853458565961956554405367962124304),(28,8681455689092970828780990790467628),(2650,21468314432976314814761518701303242488005775589406),(2582,2698708710706663690211022015186782654042996766),(2097,1094415466887281124072015642682),(810,11752113860021298032207702041810048047548422507808440596021264),(1667,1544923890370725109333582102018818724355815179364912922654),(2038,56997631207727016651187525527107354073976181979962785700371782349429030502416),(2141,49696252303707511189931079762366379944235305771154),(2219,57903029920706818529621135587770971724955895531359644978832427647872339910686),(1905,105324445516926028059747652115456577594808669101041203895681679376),(2518,1940385356349735889016010406697813365550759943),(2360,1341991083180964198701786833035),(2026,9087153404207741840736762195075136),(2427,23203847627306762030128394440153828573847195484190),(802,564911269557231697537519440477185774043270),(2508,37819165089262349606305301967983582262610480947230),(2404,68514593874619427618454136612629569707328643858694311863331022307117751111136782184333404)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57633777504429457 295480128529827450 112952608568583962 234686885158917834) (.w4 131245217925371410 105205337874958378 267021362799513058 338447771674683978)) (.seq (.w4 268177043074131973 199779924960551602 205270306201608658 123112010057062890) (.w4 106652909445128289 123086673982983305 91975764816627754 198798825696332758))) (.seq (.seq (.w4 331897939220304134 57915420019597226 377811550897243750 259312578481561806) (.w4 103518686994439326 198798864377252710 105205088709715346 373028194099602926)) (.seq (.w4 73542847699691974 45645515835376338 44263669110612914 348965721502457334) (.w4 122515726779321515 90145051128991394 310787182659964206 279998841559123538)))) (.seq (.seq (.seq (.w4 50736326288015854 106893861285466778 111115728286322146 240873536475828842) (.w4 81559855070124738 279717718913650254 107597162173898434 17945470787193322)) (.seq (.w4 72144763290918 40042897132027914 238771760002303098 205417490602856078) (.w4 165300618990522002 242568944832158906 233279501779672242 170366752116642498))) (.seq (.seq (.w4 63835057667085035 112665421123099918 170508661946655638 337421944527459038) (.w4 76070899569073406 64812896992431246 58196710278758402 58055968495312598)) (.seq (.w4 102816266698431326 73546180548562574 258750916915827330 258472246656703662) (.seq (.w4 131808051788324022 240451958529697470 167550778184899262 166282663197482482) (.w4 81559842233848542 105913496530652750 17946007680912370 40324372053165686)))))) (.seq (.seq (.seq (.seq (.w4 103519709421179310 364585662877863566 73539359998285518 258750916915827330) (.w4 233421012385340550 102851313559214566 330389790236938869 125891459461089074)) (.seq (.w4 205410365370469390 102820462977033822 167977586295642602 73546721631735846) (.w4 304637815145300690 128846571846084286 129832959425186446 138138111922343526))) (.seq (.seq (.w4 44263565782091294 269873916007089350 142641793235092534 133352599297134074) (.w4 300829639214567386 55946065856766270 353619740001574 238771759749073718)) (.seq (.w4 205417490602856078 137293532562529454 141659401155058154 107562949758884582) (.seq (.w4 104921569498302070 134760468315708510 139021303243935598 205414600202454493) (.w4 233273557367980870 164316680786614754 188664833180636790 181592303152865366))))) (.seq (.seq (.seq (.w4 7953122268488598 234824555952145958 111113640875465222 354177436494005454) (.w4 242280937242823810 257064425097731206 111960024308849842 347695046675074190)) (.seq (.w4 46374645457297874 353551005450478 40462042979304570 233276409421306498) (.w4 237636861046400702 42996460483183430 204603366584816802 182185990823814997))) (.seq (.seq (.w4 204570849409962466 353486555251006 205414080385713274 242286709624219770) (.w4 131808545792793734 58198235208683030 240318558147250998 184869722910135991)) (.seq (.w4 187961107082711590 125758032024508086 240457341224029902 128847651051215546) (.seq (.w4 64257265839836122 107597359900860190 101262398895359794 258748108195564342) (.w4 257064906132757222 62005526148095154 25407139014449838 188705270459081170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163472234500532113 282116849159179854 107735086408861494 202879263668502530) (.w4 364591551310143090 73259620214705062 291264115789470906 138985603465291466)) (.seq (.w4 377537608993541794 71254112282290630 100840629081016210 107456373095598762) (.w4 73257073457170998 121670635291908782 352339560154074094 62005951254302190))) (.seq (.seq (.w4 258472280845261486 304627068909457262 107569714357807594 104921569498302070) (.w4 188701636896037982 341925015863626937 258327501800410074 307870541304536242)) (.seq (.w4 212328202444254 348960009021882370 29484746510737967 205547619573898742) (.w4 280711458241191490 8374428200534358 30188201989703162 234827674101286002)))) (.seq (.seq (.seq (.w4 282397057095768582 242002623109472730 233138772800379714 44263668852136422) (.w4 12078889142526870 355013224329972197 150662227996123814 280737026195525838)) (.seq (.w4 320847640129250205 252701876506794625 353550150510270 238769882848370170) (.w4 269020845298851783 234398293514060842 336725137558152246 272548069988572170))) (.seq (.seq (.w4 245520429004955434 307864606584543722 233277143677996694 38354987950217698) (.w4 128290227790128830 268318824102561890 57634340160997374 347412476487599750)) (.seq (.w4 12041235153887018 307873037868402950 258331556241804950 242002133704711310) (.seq (.w4 233136122807655130 56654232992946662 125753694076473678 349805134122884907) (.w4 55241167134197234 151367766535505218 129833126969543254 96055459731539950)))))) (.seq (.seq (.seq (.seq (.w4 274230275368617582 73257700387135274 154326037108300502 155868119173503718) (.w4 296155427396325694 147848122408044698 154323408402979566 155308575117613798)) (.seq (.w4 305016713729478790 349804657247330074 119137675019096066 129833127024985494) (.w4 233276860386058706 155727759815151906 148834633577333994 89870316024269911))) (.seq (.seq (.w4 151367766819277206 155595083782882142 242424835566404174 131808550087891694) (.w4 242284295675383878 76671499307517514 78744160296575201 343049575774750918)) (.seq (.w4 307865594462283986 274652599707569814 119558478574456082 89160207601831122) (.seq (.w4 58478219614161054 107737839528380014 44270506499443694 258331556318742090) (.w4 146582636278652082 242284295852595682 131804899313914174 363319583737981382))))) (.seq (.seq (.seq (.w4 304627069138307106 125048065470275371 281091340636326830 222305648581210) (.w4 364168174659895378 233413757959088642 348959953361508834 262829795980650687)) (.seq (.w4 94509099870788882 268045419341876586 258748339902810654 242568459502164710) (.w4 366977619294916294 71568975021280798 241864759003128938 146585488051998854))) (.seq (.seq (.w4 68999091021615438 64249500525465138 242287482567198490 90293932060155054) (.w4 30199389594554574 320960030667907694 72698933724645690 115478817960299170)) (.seq (.w4 69596562813946342 58478219649943782 107737839529166446 280704749587467246) (.seq (.w4 202877829064102222 241861915810271302 363319583818062558 304637776262926190) (.w4 242291107521692370 366660584132385966 366727631599239794 0))))))))
def a10 : List (Nat × Nat) := [(757,4908882930626186365118691373367430),(874,859444573332149552472190432559269716496081509992392175607707710242832),(870,1213258316228594773323473739946),(843,8965456465265587072683544470069402),(180,306290854330835405869643518457167661760542),(1340,4908900263599719063312286501453962),(1441,4888642614308711526945452140404832),(2187,502298979160634246971436115341036202131490),(85,2256013044294535265683660177765832048347305214707444867102),(2279,275392216451319942872185374158639014964827957450104866),(1936,23202765913205003682102507420406068970257559863303),(2033,23202765913203175912468760017233969818741193850886),(789,9408852898021901590675),(2280,20691779609042637324317254158064624601097831268080090721894416),(2203,8965451513505909560020807927316538),(987,21468314412558542032007845321080201162687007686686),(2605,16625997392120417654339688339656666695045992554543)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151367766609176757 88745408436831042 73678469671751846 63828851229269262) (.w4 80861867148911650 12042360599550490 73261488690112234 257064425097731258)) (.seq (.w4 95492836368784526 58196830566287154 57634322980211726 109004116116311046) (.w4 242146234135416470 233279501698797302 242282788347774150 148834650756678890))) (.seq (.seq (.w4 58479512629355806 350549297524050962 242005445220962509 32310116764588770) (.w4 127160939994491238 320952475716363334 64812922713870442 72270579401820094)) (.seq (.w4 345584216277977250 134763530520304342 44269054918463558 53379205534257486) (.w4 30198866659444270 347414890265252046 350513979823824322 233273699102690402)))) (.seq (.seq (.seq (.w4 155736366848872766 264098438952194118 133352599297134074 131381647589183822) (.w4 101129023206394842 107596182921350474 58196736054200810 138988816144206866)) (.seq (.w4 258331058183281842 304637776381156070 139024975440970450 198793684485481913) (.w4 376827913141814910 73257704630592510 62002188918004606 17664253499837459))) (.seq (.seq (.w4 28922999389095458 193168054707487150 176136928869288498 20764893471114474) (.w4 96901349245096271 244818756077168394 364581621175362362 131808219298731202)) (.seq (.w4 77204576642243238 317331724005738382 235383988344529365 15130162961916122) (.seq (.w4 98033343823151962 155869953256916658 131806033139139150 56652544968296162) (.w4 252842183313823294 104399155408082638 98034670851659853 73261269453311046)))))) (.seq (.seq (.seq (.seq (.w4 360820037236754146 96483427613088893 80292495950023354 23438588154546402) (.w4 180366264733992426 354165900203197946 104363116166972538 233283513101780022)) (.seq (.w4 77064785208351210 73258619536475822 247775905408552870 186971104270814882) (.w4 200205191257458250 101550294902280527 117735802051955118 64953312357852162))) (.seq (.seq (.w4 107737839482898054 247630666686598114 117765931158150018 259310598363882277) (.w4 198799534408141494 200062177601326354 247629846392934734 140950486744505218)) (.seq (.w4 125892743774374931 77197027148734707 193168054837512078 30189116938453658) (.seq (.w4 272539759009926762 199778215540360390 40321301201363186 37931938021311890) (.w4 107600933268170874 57915252612336102 96759980555308674 131381647518277894))))) (.seq (.seq (.seq (.w4 304633618713091278 186974054832605218 200203099653084046 255800208851047998) (.w4 57774721335237730 107456360210695806 363846349614031870 360822859095545546)) (.seq (.w4 297450440528045597 366171167275557070 71996242640832497 61018967654073958) (.w4 218960158145059570 295454574513694753 64531155679120090 61161040920125626))) (.seq (.seq (.w4 373592620579789554 304631050425275950 100140098259191842 162452928020680614) (.w4 128847032643692578 64537413675590590 218920365310019174 255796649570145386)) (.seq (.w4 242704854878985314 200343132872054290 140953274022961618 131808219298731202) (.seq (.w4 117596785560098362 67773014210184246 250590930229069714 381058249682135534) (.w4 247632290411780774 105207382259342210 255798195733047791 360786618133457062))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105205088709716462 153335729377315858 107561944642293670 259311766789621366) (.w4 377708209599224958 98027026080928137 304637793671779858 240035347910562054)) (.seq (.w4 129832409751136227 186981300317525362 251435187438687118 105202623499380383) (.w4 352477247252126 205407594933982766 233275571999023346 89160907677571562))) (.seq (.seq (.w4 246222003310892562 297451634519251698 359240356896906410 153335729377319590) (.w4 131808219298731202 15131643638549998 57637896396415202 118300744598488686)) (.seq (.w4 199780144027863770 186974510270976394 294780280837705198 247779521845206114) (.seq (.w4 140959604921666334 200349111198748934 272399107387722459 44262861372336350) (.w4 128851267475280394 303932431173617350 57633970837066546 200342797626319054))))) (.seq (.seq (.seq (.w4 133071317640877250 205272763080445422 255798187168437354 198794758401894566) (.w4 140951912784668686 97786666559803654 97745396236492213 100145896560467050)) (.seq (.w4 125478434108806674 73263159376415762 279824630289731846 113226807944485778) (.w4 60167043705408618 365714547651578870 125892743574004734 334781192581875746))) (.seq (.seq (.w4 384567499856354593 57915677698361462 286901296545735906 242990848051842006) (.w4 240032465825112530 198798825696467946 286932855962142982 29490398985130505)) (.seq (.w4 324087930960815098 83248550200281421 324053678381533290 260301915469585242) (.seq (.w4 86491942117907614 23438295988635910 53278921251294902 353486589068766) (.w4 104360848412836986 153335729377323130 140950486744503490 233419393193417746)))))) (.seq (.seq (.seq (.seq (.w4 56653958135355874 348964669204792518 183874162384347099 97047459985696746) (.w4 58479147363142982 351634815893964398 186979050084439410 252701833534970534)) (.seq (.w4 233138772855168502 56652905921581966 293694603383346750 46374254695490901) (.w4 40322512332324866 43004264239013850 334750212811982058 233278655689203190))) (.seq (.seq (.w4 304632360403802594 176138672683550754 200203378652941330 368634383682180670) (.w4 66791673460787470 276066189203016290 107314540396349218 57633777505601322)) (.seq (.w4 240030022195813698 60309069687237142 20760095982396147 102106583363657883) (.seq (.w4 91552856580232562 304628267392501358 200345924407592994 35545176452468366) (.w4 359057770256467230 32863468666428954 275358507380178946 131099051405811674))))) (.seq (.seq (.seq (.w4 199778593485955826 242705773754262826 153335729377319954 240031104416289986) (.w4 200203378652941846 114603217200813630 296755506230004926 55353773777554210)) (.seq (.w4 361655618569782 40330251905861098 73553749149166 20767350174984342) (.w4 233419393193419950 44263669029345762 306008297308095686 95355444473039078))) (.seq (.seq (.w4 52848552611087002 53834835999000974 357738742092806 129831254306521686) (.w4 272548954520618106 205414600193936278 233277762317654506 186975867207222858)) (.seq (.w4 60167743917065414 79421937488434282 48240220221803618 95351604817496709) (.seq (.w4 76773770978068270 373312082790386174 183875996050990930 199778593484776370) (.w4 354209004717547482 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1075,601690011178176569291471854237609334784058),(987,2509114260905420891224340559794311490498461726),(2254,21468280955994398940515238494127158333304296529950),(741,13060920867213843996706),(836,102444712169291212234558023567763123495506066457099182584940462096),(2108,1188495283796591051314474131552),(1107,328069590752405813502223200213394747637776),(2563,71031992861726828064227405),(2601,22107777156618425836904706226596696330015763153030),(2654,21104030016570480963543183989751914501),(2094,1483631551533151138990849216472887458468376013457079238672),(2683,348487363656866332671601371127527129743437),(772,1440714193500500809186351741187757710496680425184083296272),(2378,22107899822968013731983132814529057813759693733984),(2236,99564777831793736416249662005657431564541509949905542805339750416),(2086,7464520984052910121198337432870957),(291,386138965413737613300368904610827829297361221547565072),(1796,856081984769288193840011269152804396758965302722062810934032518594576),(2038,4888650044064751945036635214848096),(2284,1557204060231072697149254438925556167133308059952775274530),(342,49511178185189308000537816917505347305257680338988),(2516,352171702030556444915653876808393581494391419199755536827766654250804730700100076351001507904753749795501455252113493281162485956622)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251435234811914065 242989542426352610 106615770849548774 153335729377318418) (.w4 62002188851287234 259455673855446950 269909967762558614 278315669944211149)) (.seq (.w4 215076946388958 46235282176541850 41034347430477826 128850674776212682) (.w4 64114818986742890 107315743184592530 44263746181597950 199780882715969098))) (.seq (.seq (.w4 60316229585150162 269871545008720670 200347530824190886 186974432715153874) (.w4 377529087856022414 140950486874004134 252874323669100998 240452930237958121)) (.seq (.w4 324199965148777474 240030022013880590 91975764816627426 122795251854253559) (.w4 277894105951964154 71251376187189718 269867889975429010 140950486663766482)))) (.seq (.seq (.seq (.w4 105205088709708542 71256590221646502 334753721852692370 105205088709713398) (.w4 240032465825112530 292918134444328674 113226807947631838 107736314769509386)) (.seq (.w4 100277949688646638 72701642752233134 378376038305565354 20768312552791770) (.w4 233276216076339234 186971104264656590 57916755960570543 240031040137141450))) (.seq (.seq (.w4 120975092163578983 58761550076250786 277889450065593966 80856468155472726) (.w4 73263159436579946 133073409183650054 19044279238856174 20201724542517702)) (.seq (.w4 91127539084895766 183874643169577210 364590546239818410 245242548971841730) (.seq (.w4 123081030314042030 186974054758031826 252838726980278950 376262450460827126) (.w4 251435187533064682 198798825696467982 95885126954585966 86346046229514922)))))) (.seq (.seq (.seq (.seq (.w4 321060993605766398 282395274507135114 30334780743295894 68047187668049366) (.w4 46091538259053062 378372739628340594 20769936012282774 153335729377313998)) (.seq (.w4 233276216030466958 233419393176247266 243237229867107562 68048918778023538) (.w4 119560205174777386 133071167376526066 282671269036468375 87057305796543190))) (.seq (.seq (.w4 354453216335434758 94511118394133042 57916386640995862 80856468107503766) (.w4 199778215721505898 259879707442487258 242990779330142442 259453569232735190)) (.seq (.w4 205414033152875534 73263159330806250 240033161715716358 125473584885991138) (.seq (.w4 138981587864460306 251333491430720210 128574001714104469 272259039990188050) (.w4 68190300311849642 337849946591398914 61998735757084706 268290444001611382))))) (.seq (.seq (.seq (.w4 344287390662461326 282673064458913754 332072464145259278 193172693253423534) (.w4 183875570855386682 275354856719193654 77767360148086962 115338076172257286)) (.seq (.w4 58759668827491306 131661679199716990 101122975706193126 331656913133577430) (.w4 131381647589187846 199778215780752590 242704854594168106 252838958838782950))) (.seq (.seq (.w4 126876737936758334 153335729377319590 108725085080194982 376273196391403374) (.w4 2893904193166839 41456929420551194 20767741024600066 42996653677025770)) (.seq (.w4 63271020034238142 77759912865635454 57634937145722486 52538839447570018) (.seq (.w4 86488982680044858 53833504786158598 52606745899500742 71435328516982601) (.w4 58197324471667178 57774506410313330 22555749946301534 189926136080040102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12456712998789111 85639438289540426 87617871977056666 25263347950356822) (.w4 52565462658908834 129412031432823190 90012698450135250 176138672608972386)) (.seq (.w4 58197865645020730 57493022851139186 131665531873991774 233419388930826474) (.w4 304073910607390398 79448741065067110 63271948846046962 58197324479137550))) (.seq (.seq (.w4 57634322980210290 133353449821505122 183875996112066102 205274923499068646) (.w4 309279861678512618 70375233226282 40322697058654850 180358967535674262)) (.seq (.w4 362902671439889878 95497504921422378 65937285022681094 153341291130062446) (.w4 183874840822875370 296467537348854850 198798825696338386 280147279161566910)))) (.seq (.seq (.seq (.w4 50324327277985794 63553539644392282 280849129334967394 183875996313915914) (.w4 43001408232170350 133352607891522794 155876429982275118 176138672672016418)) (.seq (.w4 80297856201594426 96197490037557182 338686520274914338 108721481482702154) (.w4 337007398813500114 255510690427505466 198798825696339738 138982949401468406))) (.seq (.seq (.w4 93671306430026063 70864007676103162 70899303755876310 332925066484323605) (.w4 291408375012723314 162490481977263902 140957891110578022 69737403640517518)) (.seq (.w4 58197156964534762 57634554908444274 58760510657988194 58337473576371842) (.seq (.w4 57774506439025998 233419388789922910 285741338621974034 193163124052263734) (.w4 365006513789149422 319126238646573594 186975364976017998 246363346552689550)))))) (.seq (.seq (.seq (.seq (.w4 328841085313555194 42997031744904398 304636496516290094 107595590166055738) (.w4 205273424333440630 73258164241504746 82834578930374162 128706380942346330)) (.seq (.w4 285810641137213679 72063396814389 285768112501622046 128572747314825398) (.w4 127158474721142838 89299914268680658 73959321858934946 82685028956571762))) (.seq (.seq (.w4 58618957128468562 57774506439025998 233419388789922910 140951062220702954) (.w4 309308561749773922 75224550718771605 176136885889337754 12461118549757534)) (.seq (.w4 21041498223477138 126734471356687366 238762676143720218 12174245883872378) (.seq (.w4 362895562995597322 176138672608971262 58196929356306918 57493022837376626) (.w4 101129182151383802 205273424333702782 200200806052600298 106472211425857098))))) (.seq (.seq (.seq (.w4 53375065164289590 30198866659444270 285663267809204710 285632627471100113) (.w4 365005143827223050 131666017102531682 242992329826442458 259453569446388866)) (.seq (.w4 96197159540298062 69738709086833994 57633786115197594 58055968495044214) (.w4 233419388975127646 153335729377318418 108725085080194982 269875616868008658))) (.seq (.seq (.w4 155906194192406074 19782729138512033 31500662442623870 193168054724274481) (.w4 104923759704343390 41026676544410995 191791363076194894 35678359932970937)) (.seq (.w4 180355733454258178 80855553282868878 200064234718303338 101967589810578710) (.seq (.w4 56648189890463746 104927848671151726 100142873007951502 155874175250796150) (.w4 186619454 0 0 0))))))))
def a12 : List (Nat × Nat) := [(703,348491517433498501361913814952125540647008),(874,190088477624967797717347054277591976474719060923506833),(793,12856987978140749793867303364750324903118314072598255437496459),(2597,14963848902637536851337741533500121188952959189069702535010724625651957899),(2236,852707878126470777242760456827350876238007950350588717008546341044240),(1934,8397474707267040571482105344778270),(1917,2509114256419033009101320803888520499768590366),(2267,12053469900434399685972839417817044355276412023298913110171682),(1995,815628077326926721675142859861106676284329565217079388602826857955358),(373,3212299241261221947421170072155422812468371158322427322397),(597,842594606514505424558499167593994946510832221270764864995505268310038),(2045,3434595186478409854963531263340635179085701145),(503,22198516993295734204206126379830345661583892814179127803396239),(2107,21495371233809744645743432276606669314345438679140344714592272),(2030,317313017137742524205634322430057604303414008834752552),(223,25812999481596608242714957926192105682871722467226901201412130),(1362,57450358147597951194827134335063353820012449902568895223709342695805883269136),(1423,17363405486714091756627179847686335517083926696559042390726430789378387983695966229248040975808577552)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153335729377318461 108725085080194982 269875616868008658 316559906477381178) (.w4 106610423639641074 352203362214545010 304632360403801802 121670836981043462)) (.seq (.w4 100142872764947786 125048065328880374 176172830483876782 336443834410935849) (.w4 120938955291692742 80856468393895466 246230503119850586 100285122293471994))) (.seq (.seq (.w4 119700320120415594 95494103243492462 58055994264716926 233419388975127646) (.w4 153335729377318418 198830715761267598 263822732044995565 198799113516682150)) (.seq (.w4 108727945518323258 376265916540981158 299388064481487338 58198235036065938) (.w4 153376518721833782 58197418954006285 345590985193362038 364584305555477214)))) (.seq (.seq (.seq (.w4 205408608497117742 348965996320594410 300828157428673071 364626258816076598) (.w4 81277851706263273 125754140906951274 46100708172174062 72346676823794)) (.seq (.w4 58062690222802550 384291509590103686 168966481005455918 258331509169653802) (.w4 167974360858827494 138983357275116122 304637815145300690 294075114774439614))) (.seq (.seq (.w4 139693693514223142 141934085869080170 125752847870008966 106899650923138766) (.w4 73261750636979062 242428164387449366 58197157000845810 100699431769934646)) (.seq (.w4 40039817808389786 40321301203321150 348965725805940682 140108102049894255) (.seq (.w4 375710178013286238 347695046675074230 233420518352820910 138002695976561079) (.w4 94796497454960206 140108432496724618 30189116941206858 56657832083394154)))))) (.seq (.seq (.seq (.seq (.w4 142076026000445374 230750680721203882 347695046675073690 40321301203321342) (.w4 48063074191606174 131807944294465550 44974516199299574 242283926304395114)) (.seq (.w4 252139051083962858 205413496271608554 135997127907023878 375738185261844366) (.w4 141938006957296889 317718928013329194 278871563007886878 103516569826165594))) (.seq (.seq (.w4 131241949270450858 89304969611254962 57635577135826550 55943459035220782) (.w4 634274365374474 233839359361614978 138838904775842818 233420518355960914)) (.seq (.w4 242428018365242298 252418954087701166 48634424156726974 373589065156068714) (.seq (.w4 22836060885550282 82406049346028270 45955014132173270 347271829205356298) (.w4 30192454279040910 328561422635306602 142078826101278098 133352599297134074))))) (.seq (.seq (.seq (.w4 44966815217421274 258331053791711178 230746149530705074 252139051083962858) (.w4 107596535222049514 57634052422436470 240318558147250990 353550980810022)) (.seq (.w4 40602784724485242 22448851310936734 131807944294465550 252279651092077046) (.w4 135988284569362518 203588126538009130 252418954087440470 135991840601214626))) (.seq (.seq (.w4 194397988459711018 190918862150503674 256923678864378458 93281662650621066) (.w4 189225502400776841 179511910082871694 94931114643854595 58197865811090610)) (.seq (.w4 100699431816465206 86345109899349347 127443570470358370 242285064521326026) (.seq (.w4 240311497136741510 58197156989577750 100699431816465206 66220078554877162) (.w4 125471403005774506 164040776337623643 119982051489978858 360186092614389086))))))) (.seq (.seq (.seq (.seq (.seq (.w4 252279642570557006 205413500560416854 185390119394417670 139724264920918238) (.w4 54820814513310973 139682878722870610 44406115784265054 257064416502026094)) (.seq (.w4 233420166277045426 117167410164341234 55943699323356774 70813310844938) (.w4 233839359361614962 291263931115312846 319407739291242062 89302267936180258))) (.seq (.seq (.w4 100743506755782262 160934196262152557 141936830228927542 230465031090285230) (.w4 252139051083962858 73094118578922 233839359361614962 291263931115312846)) (.seq (.w4 81286501951807262 240598074519265106 349240762458769186 258331556523999954) (.w4 58196929618970658 240318558147250998 18655818813384382 44975654158148114)))) (.seq (.seq (.seq (.w4 203441036784505886 233420166389241498 78071959329270 40321301167932530) (.w4 373597032459706899 190594313979495626 181346127406237990 314198957626529067)) (.seq (.w4 190629497227121738 360219291543340362 233420166389242878 40321301203322150) (.w4 48063074191606174 233842623352078350 291263931115312846 361067684087956718))) (.seq (.seq (.w4 182508461417894458 88174740260328413 352391499157090 252279084187452538) (.w4 178990604031041622 183035041415763349 30191851655502314 182471614720969974)) (.seq (.w4 17945445242832110 233842623351947274 291263931115312846 188247422474166803) (.seq (.w4 306883649048876270 125751808528294158 106753394393681390 240457341325877566) (.w4 347412450777696518 62003473143505854 89301219972285054 131802433868465970)))))) (.seq (.seq (.seq (.seq (.w4 347702623037229886 242287482784786886 258472242362915974 291263566159611938) (.w4 25410819863288298 359514801044891335 327004840665220574 142078641417690854)) (.seq (.w4 246794277713416138 89301220119350930 18086002106893942 345580917689224206) (.w4 125893705604727818 350234699657318094 131100172655077150 252140507195713222))) (.seq (.seq (.w4 73261746327067650 233422013095946730 252418954087832050 100813885394584274) (.w4 106900733222653314 349243287958268466 258324435401513646 349286783043837106)) (.seq (.w4 235806900874576913 137437272209562242 348966301340733374 136737145206509503) (.seq (.w4 53839375836188430 36380655772566654 233138768588506126 137757466334141438) (.w4 50313873304921837 142078641416119322 141797222271225802 131107624358055530))))) (.seq (.seq (.seq (.w4 350088571882638282 353754519864026830 252421981997704982 257205158291118822) (.w4 350130336150128674 69455821282024741 89019968279225842 90153457670228650)) (.seq (.w4 133497752019733034 36665957866215982 134904048977904686 323212246975315986) (.w4 32158634238346370 44971900551636046 135044743497325030 133775090943856354))) (.seq (.seq (.w4 252279642636884802 131802893600889862 335035548163876542 89158983485949686) (.w4 118433351754779118 235813906054056490 234828245329445906 40611370357817362)) (.seq (.w4 238762130398446714 233138768410777298 134619533052811754 242005500946878170) (.seq (.w4 131811341692774166 252420384328982994 350130336266918630 33854562385862141) (.w4 634360261313586 323072621922156550 335062147861126142 0))))))))
def a13 : List (Nat × Nat) := [(2390,691537848447006162234810347543201230569685),(1089,345767098502632892916913486908634071973984),(2590,329430720179519800319064129189506668707936),(180,37388715988681210542823672106411622430),(326,45758109273510720711260356426683454640462069519808074900612470336155269777231495894794245),(1008,1094415467957205800492706513035),(1344,1509878793554732989976305294715407823002904397204794575857797940150280),(856,5207572495042513778454703466652577857568440384),(855,1213257712097739876732885352618),(852,345749982704265877403904829298003642138683),(1354,221516517066491531986031131757857328646968045503545352),(1296,49851202197957114121195044174179991557),(2481,2509114260905420891224341482212589864873361438),(1007,4868283427937965205136393640730640),(2487,104501341720559263278935669636182075175679965778980810280243806224),(2380,788668130357972478676970085246600342236868091363409100571904756006923)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 16114560558245169 342629535660484286 42855864557440734 134201705936520370) (.w4 249888350671669802 113093376222369490 233420239267892406 135182448575842986)) (.seq (.w4 241864866433666802 384287025623014110 252140507171333726 242568455201692674) (.w4 348960838147054730 174867250835400415 63969116547255838 44966707833808570))) (.seq (.seq (.w4 258331053903385558 58197156960741234 232295073821165170 30193410877659590) (.w4 127164307238490894 326020344179926678 35399410383529658 258751324843609218)) (.seq (.w4 258612979851270886 64538981285567334 113084777461516402 58760188512503414) (.w4 232295073821165186 128855814758439366 43000566217517258 173188154603537374)))) (.seq (.seq (.seq (.w4 178671109973938998 40463447438989954 492591965471342 233279583200674826) (.w4 242287285167397346 131808056213046886 348966451760664206 54536200079840215)) (.seq (.w4 35404830628979846 29485094537208158 128847650935341490 203441449253803150) (.w4 372432229889151534 367405162824273434 31034246294866170 19915868587360758))) (.seq (.seq (.w4 211108383621434 310405681298343166 203582985433716370 252420384444584878) (.w4 57633970846243558 131106430294237754 58055989982865266 177304700566576222)) (.seq (.w4 160656848782172693 48907086951649751 185286480472778382 322504856370256614) (.seq (.w4 26533862501483758 192459759042364782 12601659681871518 235947479430005598) (.w4 88182076060408378 81278762385745538 91560948512132686 131245101912493666)))))) (.seq (.seq (.seq (.seq (.w4 67206220401154918 89305334729737830 74944484277422086 44410475143825030) (.w4 309982021429297262 49611375560556918 355295790404141062 182999574957202574)) (.seq (.w4 364128653576577738 183035040514409306 242290231400142494 307030163130061907) (.w4 109573719027024174 19214590828940862 212417639716291110 12602299680489862))) (.seq (.seq (.w4 35401789973401150 211183673133963134 208227550226093842 210057068855367526) (.w4 209494148966061882 190921001024558910 210197845094892382 211746000320534370)) (.seq (.w4 213575643505170322 215827503450363846 217375671658682370 219064577355225146) (.w4 220049765544303558 222583113351242846 224272023342880966 225960911859030254)))) (.seq (.seq (.seq (.w4 227790559339026722 222865769450379602 236235074824378722 284366965328517694) (.w4 258331556386248686 222443488278944490 257063905400921222 246931450479451138)) (.seq (.w4 207664514371622710 205694129403270910 257204041647725506 227649628560366598) (.w4 13159292319761646 310396537053184566 131106120830877974 194435486775316130))) (.seq (.seq (.w4 179481416921193190 376267608634891534 258612984131296442 309982021429303178) (.w4 194474674029137550 372471141237199309 376267608630035290 258612984131296442)) (.seq (.w4 325174084997942930 19914692045904902 70667533484038 348962624736010570) (.seq (.w4 307308292484404631 194434777969918810 80863636470179478 242287482673632338) (.w4 246649979690097846 76070663363036994 242429731871591630 58055989982858290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 255510699017701458 74438390777070 252422608890831178 310396537028682346) (.w4 257208602736397986 127026949027636926 80864899375895966 203863262253880470)) (.seq (.w4 70705908226914 310405681298341894 131245101912631750 242429731871590186) (.w4 257208602736403050 131804727491364078 70971343087294 131238341690852334))) (.seq (.seq (.w4 314478860494214819 30189726730093086 367405815640821278 177404481197118234) (.w4 246649537402442678 258751281893936258 64535983409273574 309981716470892134)) (.seq (.w4 72272722838228622 255510681837309070 304630363193023630 29493833718278598) (.w4 372435910500222154 367405162816802330 9790586426689786 325173973287502138)))) (.seq (.seq (.seq (.w4 188382400525050186 178671651128284390 125893684155982442 131241777489710582) (.w4 352065622852044390 252421982109111538 73261711967460070 377529088080029406)) (.seq (.w4 353789510847375814 143350290961336181 150105789448784354 23434267177592682) (.w4 151505519024343554 129830519973413170 55390078196718102 37937358334796670))) (.seq (.seq (.w4 156431090585248846 245523929483120994 37647619635086226 6264048740271670) (.w4 36669311940886698 230183448654970898 233135671932426726 233419397240658942)) (.seq (.w4 144713506336218118 43003482739900494 323214059597402230 125752787699303390) (.seq (.w4 32165910110211790 238762379503273254 131808356790901134 252419808759971950) (.w4 57916651518404286 341929907830988398 242282075326187230 63122878043490338)))))) (.seq (.seq (.seq (.seq (.w4 95211030742633094 89019182300202606 144469825756931946 37936997602889938) (.w4 156715971471025230 32166008885025494 235806892247811118 238762388093469714)) (.seq (.w4 252419808759978382 233135671932426726 144716499928423422 2885202401238466) (.w4 323208433084080546 5991777975075806 73261256709963886 205554126384333714))) (.seq (.seq (.w4 252279067020302826 202838089026965154 268044410103858910 323626990625561010) (.w4 149253294263829558 73265345289588886 37648259763743210 36669311971819530)) (.seq (.w4 230183448654970898 233280090190190290 252138325124652034 61860316259395262) (.seq (.w4 323742032332924582 285349778228052402 57634907126834710 91552491727292898) (.w4 281974724324430034 245521330923832402 40321301186282386 40602784752015918))))) (.seq (.seq (.seq (.w4 252279066999593602 125475165519810210 252419808759971950 22026320082478782) (.w4 26959928501145190 151789983263433554 327992678804687410 131385684768135746)) (.seq (.w4 44403740881519554 73261256478756978 34269632127501202 235806892247810894) (.w4 238762388093469714 252419808759978382 233135671932426726 348962431464315902))) (.seq (.seq (.w4 69034669418775375 285348416673876994 148168776287456818 355020272371304933) (.w4 270150138026330630 127160841315746874 148975190568149986 235805844599669582)) (.seq (.w4 351863083303954 32165802538763394 233138768560331150 252279642661263850) (.seq (.w4 131812179162766342 341886727522032450 106188613904731642 57915596091754410) (.w4 355013031026165350 73257816291609090 64330454 0))))))))
def a14 : List (Nat × Nat) := [(2380,175119503422299089540497015803710643630368279228702731),(2487,12756450126458377571229583782645674571485869276047490853093392),(1141,5585639994946195526160756462771128765294100594278473571082212984603221770546746318852),(1447,411090013235466811593178250252039133184004),(2172,702384678603142161871185766331535226806276),(2513,190086833246021821248584812970409435014072808665251870),(2473,2821372338866472028136004887986810795965808656),(1052,76472860030788103310647443),(42,104501341720559263278723796222743718165930423019596239656576352286),(2429,23021338347660957422102421740343195362873773391888),(490,2865965660824543105384894355010875988138770460)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127867389297493929 205554151956842411 360227194546618854 30188653008061238) (.w4 20760096004182218 73261565962424422 56648211441454754 29808557089820986)) (.seq (.w4 38210767158714697 15270097243800038 373588979274159826 146445059795124814) (.w4 348963333427496522 84515488389825595 257205604952772790 238734484989614810))) (.seq (.seq (.w4 49469233907565686 371485226955769394 131386964475577666 274094627593064030) (.w4 74804575771633738 57916382100392938 89441394765268606 76915784100284898)) (.seq (.w4 256923983842183722 242002133532089482 148690528825842402 154886336986023498) (.w4 53419228145228518 371487593482748786 151223352555143994 144045981195635594)))) (.seq (.seq (.seq (.w4 146441378987705166 154601859821143294 29808557089820986 326302759471089585) (.w4 57633768949221302 355014323811191270 129551651991266410 127867393592199202)) (.seq (.w4 205547709743269635 28931632333258758 151223352522376598 268039054160234242) (.w4 131802893610327042 155164809677967426 121670278530046694 90012844487805590))) (.seq (.seq (.w4 76952175360936074 71315834216965 50314539343751166 80856034400600922) (.w4 29767905214137402 155032778190423626 242002133532092870 155164453290187490)) (.seq (.w4 238726874307694722 270885024062709266 150527262944076045 279195837521926886) (.seq (.w4 220720735920757 12455854001037158 128849661237592926 321096460323196510) (.w4 326310335823022726 95211193726864610 89158957716670062 88316783377844718)))))) (.seq (.seq (.seq (.seq (.w4 91553350474212458 131802893610192482 44970096668515038 125474864793456954) (.w4 55662214894692030 205554238173948030 330240522886782778 252272581398692658)) (.seq (.w4 330276622110235654 40181985561877121 19914975225249814 319377130251165498) (.w4 64531413647034338 76316336746601658 129418113067320950 49477853644525206))) (.seq (.seq (.w4 235946409965192758 328975109576006202 146445248877107842 242284321549387074) (.w4 49329290714196095 239184488934876350 299813326567185030 239229195483022418)) (.seq (.w4 238874711270825249 258469124315743554 76466772256166202 94514502796512446) (.seq (.w4 74387770901989802 91835804663088742 258612984131296442 80855922728570350) (.w4 28507713497172510 127017831778291874 63834434875368514 76494048356928506))))) (.seq (.seq (.seq (.w4 58196744644266062 95493308628797030 150528542852975250 147148343372480790) (.w4 252279642572784214 44973519772523706 91129991196904942 146442074962858086)) (.seq (.w4 205547323078283394 73258383276186630 9078389551635174 38915476752113150) (.w4 1619626013950878 27700750212072210 114775336687706561 147143700600785566))) (.seq (.seq (.w4 211713988174366 150520476959572754 252418958168621506 44973120340827322) (.w4 91129991196904942 144049434581602406 146442074723520626 150561322098823298)) (.seq (.w4 217655097815013405 216109034082206374 242145448134252558 216284973304190994) (.seq (.w4 304066262128855165 21044744978500222 218079337624836078 250167570871949378) (.w4 327573219532937306 74382767169805950 258612984146238650 80861080984819846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46946420395970138 215121195932256914 214138872633432218 213153740278667450) (.w4 212309341117421782 211324195878017258 210761267398777082 209776139339110682)) (.seq (.w4 208931744473225522 227083985512372414 43559925782615850 55944283389892382) (.w4 498922872702174 207519159599562770 40322529549555546 38914145503487998))) (.seq (.seq (.w4 221881161079528066 309980634044110654 230323937215060470 110411340746267006) (.w4 151223352815849574 148130924649718890 29770039795590822 148693625402759050)) (.seq (.w4 241724021452116282 228212793190459206 258755169010654446 258471799966472934) (.w4 225539519762602162 205834862639258762 350086738049440910 376273196391409350)))) (.seq (.seq (.seq (.w4 81568555585611454 335030213829692922 344884411753890898 144467051373724690) (.w4 50042036511769766 242287280783426746 77760187701730014 233142195853919862)) (.seq (.w4 233419397252055954 156616289773890218 131388420526508013 493854956790750) (.w4 42292669884859406 242568755760137182 72276081397144714 233142195853919862))) (.seq (.seq (.w4 3871262544173542 252424412990871250 91560788345595582 151827955279925466) (.w4 268038616345677941 39059070492017718 33857246571466390 34130045665083394)) (.seq (.w4 41306459313734810 42296247420134234 156575238387598302 252132578339258826) (.seq (.w4 89300172132654254 108580748307532786 32165631043774046 252424412990871250) (.w4 91560788345595582 148450255559397498 147288977808498453 78548543538670)))))) (.seq (.seq (.seq (.seq (.w4 41870667787206674 148408177577894974 44544714338666058 156575015042093194) (.w4 73261256709973402 119699606898809666 366420597326415478 230183787949529570)) (.seq (.w4 252424412990871250 257064141615209474 343058151755589310 149290084733225430) (.w4 302516264159609801 143623669910405198 252279642449842386 32165540733721310))) (.seq (.seq (.w4 233419397240653050 343017068425059334 125469706484122934 156721971638601015) (.w4 252419808759971950 285075162317623655 151508688693036210 230177530155827658)) (.seq (.w4 252419808759972754 132931085862020798 44544478372110650 148975010183577682) (.seq (.w4 151508401016213654 348826560169969442 326585351202735414 156574284896609142) (.w4 233278659963067326 258753575600069098 257064425097730790 108299256436426786))))) (.seq (.seq (.seq (.w4 61575376372566682 58197324502993906 230222528846433294 242002726254618677) (.w4 28644649945111266 327148799535548462 20759726622445654 281263872745603670)) (.seq (.w4 249886546854488382 242568957712866306 57634323152182410 109004116116311046) (.w4 56648194261591646 30192922205557034 258647713149686074 26960822044656101))) (.seq (.seq (.w4 370773795979597522 146445059795124814 30189726823679562 313251195652604358) (.w4 222000450838881 55802712662017518 131387608743739394 327429642893731842)) (.seq (.w4 80861866884799886 258605622370968262 156574409359557466 252135941610473034) (.seq (.w4 245518784206937274 119699606898804530 155173627305068150 148693874510336066) (.w4 155068177392544426 9931341064376521 315076058689381114 0))))))))
def a15 : List (Nat × Nat) := [(490,5213161167966142066479541163024414),(546,348488193714385265373420277362809327796288),(1924,10506570457060819918083586988982284),(2346,1940364939407720632716968054332876065324941341),(1998,21923951962843786625652255621302128698900024147979),(1697,702384015774003744593643006541291416256567),(1699,699662751974778552455499809747094838140962),(1864,15569871749011763118214),(196,3175493904632369498851444344764036978385596063293141794827),(1602,23203959136477273101633888302051788860031018467358),(2603,42207877506309507081143225003315314833),(1060,22499842390536546718167042573234118844981474861284832805208122),(333,10953610456719961760445929492832401),(1635,856077871459864595242736753664275468525981211725104983550567681081360),(1112,40378733130314731116010569458791974048042758799418),(2225,23020925698110666667444987599333178775426507956271),(1101,856081985623084380009321477764888723465854086804504362104510210441232),(2238,19579506192283515206083830524430689599226975505426175692734889102658813571973115152357415758778195984756647182340)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19211275161772793 327708167225016674 346852030558439394 147707926147172130) (.w4 46944076622012322 155026172524700534 148693625615615214 366417075496096058)) (.seq (.w4 107596182879668310 95492363764696790 245518324458523306 108300823966980834) (.w4 225542371739503630 252281244684068574 242287482524736518 377530548283186350))) (.seq (.seq (.w4 111122990169564870 377538970800557538 307024003386810834 133352607927960778) (.w4 319408894675325542 81559842036321246 107597042071051682 347695046675072818)) (.seq (.w4 258472280899126354 233418306357233706 350127080677250766 64814670787321613) (.w4 169520080732234262 125752259570373334 345592084728057326 309981939644836402)))) (.seq (.seq (.seq (.w4 71741029164766 136456602267748394 205413487675513334 252420384328982614) (.w4 242290257275722886 46655711445231294 233279583389025294 252135374486182370)) (.seq (.w4 62245311004744706 341363808544329246 40463447611216478 233279583200673806) (.w4 348966301340735970 307018837332628063 165727865130648778 169664215658074738))) (.seq (.seq (.w4 81280948413076186 125891584180422426 261148904520093174 107595719087425578) (.w4 131098742131197746 384294554837126818 257205643622819550 348965996488891570)) (.seq (.w4 62841189133231839 81568552243758910 257205643622813178 50036628111329322) (.seq (.w4 41737618457568118 58194966567521218 345588098975335438 238765171271074774) (.w4 366273756620858338 233138768398844014 145321461921686554 245520626643308566)))))) (.seq (.seq (.seq (.seq (.w4 252279642636884654 242290257289223174 91694095633983166 64251772522273470) (.w4 103658337812687278 103692349820178214 136030133555889953 159114964228573742)) (.seq (.w4 80858757365571502 107596990531440206 100980923924285930 17670683338025082) (.w4 380345306400762418 233420256448286502 252279642582095566 258331053903387654))) (.seq (.seq (.w4 136135734883064554 131804658960893994 242432051431152734 242459324382124774) (.w4 145033857972371493 62700451908880162 106893410257798966 33854562289523290)) (.seq (.w4 633372416607250 252132440934514698 348958720613096110 71384534777907) (.seq (.w4 131380406295137818 300829643445178002 58196929367574258 131801948804287502) (.w4 44403740582156930 233276830122573934 73546515620895202 133634666997556326))))) (.seq (.seq (.seq (.w4 256920101296872110 257205648002066130 376269571640990894 252420384377874922) (.w4 369197514024223442 375984342767567706 291265528731216314 252418954087436194)) (.seq (.w4 131808219266483454 304637205035919803 82404502373238818 352481259520854526) (.w4 107323246270949754 57915235312142822 72130159721253010 384710195894224202))) (.seq (.seq (.w4 55384163803267934 141372535824000122 233417421620321278 259597781482669310) (.w4 53836408223761490 48063082781804086 131807944294465550 252279651092077046)) (.seq (.w4 67773361010876502 315889435230275258 233417421571434718 79308033879475899) (.seq (.w4 77055628426550534 141231918676773406 384569458396826962 74101996391049126) (.w4 57916407848044474 110277500935277570 77198573371329398 352391679250346))))))) (.seq (.seq (.seq (.seq (.seq (.w4 238769067008918650 304633854957789822 291263557286304770 140815268291615222) (.w4 44973330744678890 15133550511361974 252279573936417054 125897094517694550)) (.seq (.w4 205413487589002010 114774708822580230 334333167441743034 57916785824439178) (.w4 141373957514535086 138278514696726826 125900930049051418 240030022204198574))) (.seq (.seq (.w4 140815268291616854 141519247756433898 20760096282945771 30192462932021082) (.w4 141381142944490618 131101289034490322 238762379503282258 252279651092077046)) (.seq (.w4 360081134571462742 343762029232564219 103241936503113402 89301589574225390) (.w4 58195499107945850 295627136616957542 363180375235036282 233844225572151762)))) (.seq (.seq (.seq (.w4 252418954087436194 370748971982065510 252418954141303374 6407552287016635) (.w4 79450205684964122 283236654193779366 6835137663668046 46514046999396670)) (.seq (.w4 127437810738462722 135742422096610306 104931224549010098 359524250072321678) (.w4 89301219931262282 73256313056724926 141372536130309654 68049369552588726))) (.seq (.seq (.w4 138278853737908358 344323835528586942 75507975404718126 80581701913479590) (.w4 384574754261207139 57633768927595158 384602606908016870 53270760701625413)) (.seq (.w4 276621781907342650 307023037842664114 353263257715786 235806776317247502) (.seq (.w4 334329387690691426 58196968016125250 56651136403833026 76775093905854386) (.w4 348962822312757758 338687491218636995 73261905324213878 55381127277619179)))))) (.seq (.seq (.seq (.seq (.w4 45673522128162278 252279642430834930 141093564898280702 79453761897006935) (.w4 57915269681712122 66079143532104354 20197249117783378 127156335761752070)) (.seq (.w4 260154361802720262 97891970719360158 245239074316684198 6830078302037994) (.w4 91551812863330814 73261557406568330 230605407797320358 56648211531241970))) (.seq (.seq (.w4 138276435626755470 141100574284777146 141523066032957674 233424607163518822) (.w4 258746647817950926 308152815012783806 55804121382584330 233842468966833154)) (.seq (.w4 6871602163816142 41307567419753633 55099914486225454 60728713732227266) (.seq (.w4 141372535823860910 252418954087701502 368384681606579454 258750105273444586) (.w4 348970085323702994 71633650484927 17249986689047610 138275216080176310))))) (.seq (.seq (.seq (.w4 230746145438768130 359549586089645774 57642492052186873 103234776947303638) (.w4 27232951205529431 352692097581814 348965734389842954 54817992607957751)) (.seq (.w4 254250027563549214 8128962429656066 307300887814537573 252273629408074814) (.w4 47612589072391174 316033793306329778 266488167476822574 47921928733393126))) (.seq (.seq (.w4 351850175726754 36522488511004686 235815035747900642 66083734885441770) (.w4 15974626246338538 368382229383810658 44973554234888106 252279642594545590)) (.seq (.w4 291263557569677346 140815268194753010 252418954087442886 259776868744233682) (.seq (.w4 128849377801734785 313532245430838094 86345337545886345 56932624133982026) (.w4 130538334783480526 110071070 0 0))))))))
def a16 : List (Nat × Nat) := [(967,4138002791722890787858607279161360),(442,120295719893927177397289094),(2602,328069590427840218122746364354957541457936),(1838,37388716055533601212661556603502723102),(2540,1617766298549689074146420644482692606185367495945770223976261110431760),(430,2819569409460698905090046860582957),(536,4005456487305603377380539778897023537400211326902403753950562127492313426360988134521092799463464),(48,7768742276151649080973636892483626),(469,23204159866327913612738007052885346720067232202898),(189,20273039353269984616363556673629175813),(57,2341879196530173846564044529234738679768877134287112323106),(1893,2341879196530173846564044549529540679913536170836659355682),(1845,190085919595597847424963380485341709124715507322716190),(839,16836215760273036929634490790716066360308085375110348289151145899969386293584150122812754837724418822018521284624)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 102108314234463013 95212185846615898 57634933055884122 18086002100078190) (.w4 496354452901318 44826004703874466 71428581287206114 112950882042452526)) (.seq (.w4 102529341534046942 380917641086045838 133211243332831798 140812090015947990) (.w4 252279642594552262 240039307708013754 205413496265187414 259776868526922758))) (.seq (.seq (.w4 97040716864887977 108164097807157930 240038934227389430 114774708701464290) (.w4 381479332681025334 81564712509705270 73257897927969570 381511707906874022)) (.seq (.w4 129695095300761165 45951307777511826 230463244280988874 233419199721314718) (.w4 21041497915172283 362895563026797570 68057710638991610 132650973500998986)))) (.seq (.seq (.seq (.w4 55384163803267934 252132939417461882 230750680876517410 11190045746731506) (.w4 40321301203321342 14567569143431370 494047977865218 252279084187452542)) (.seq (.w4 131108612097253462 199637314832376274 363180791916075498 88992928510185122) (.w4 118441576830012854 193024259218934278 158235102626913150 60027698025669782))) (.seq (.seq (.w4 10767150273991954 17244300162306566 15137382796821038 230746145338622542) (.w4 352391339639354 40602784724485242 256607729390786086 96619230196472622)) (.seq (.w4 80011712462521974 80855523230424326 132646536868597322 119980381898349934) (.seq (.w4 125478450980790006 44966815443523110 73261557308790298 247634742771784358) (.w4 40321301203327874 48063091372000286 233842623352078350 291263931115312846)))))) (.seq (.seq (.seq (.seq (.w4 131811741129976410 162739372408381906 117730914162517558 30199184273643098) (.w4 201471618055087182 363180220728940130 238762379503272222 252418954087829154)) (.seq (.w4 28404437918358530 56656818729190941 252137131181540434 233842468966833154) (.w4 348959957674301134 314907494192293099 57635594288700194 331793905353035066))) (.seq (.seq (.w4 119980390426805834 252132397975150326 60313420662118898 28368750805191394) (.w4 304630294662421710 353551063648290 205413500565128314 363181977370696710)) (.seq (.w4 119180117694025378 344145708215380397 333338809348457534 202176765915891854) (.w4 126875711497899322 55943699238946530 233842623351947274 131108612183104514)))) (.seq (.seq (.seq (.w4 341221096509483090 259451400244759266 252418954096091774 247636907441462146) (.w4 103234312962607843 310685923407891950 304637776495713010 240039307708013754)) (.seq (.w4 247635537358427854 131811741129972610 96055553434944210 67775578509085698) (.w4 157944715465001850 351214231250209854 242711280050702214 73265512961742026))) (.seq (.seq (.w4 252418954087439014 131108612142603134 259731810124114002 376273196651453626) (.w4 96479136780036707 376827878748138166 105205088709716554 131811741129976418)) (.seq (.w4 25412413335477122 240039307708013754 260021265298926179 240457865318178010) (.seq (.w4 73257704630585614 129691427629079219 95350166055487086 339811299489547466) (.w4 230746145438766182 243230083084785178 72131933533309682 126882171146544286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338692768551503758 94759518863560006 64671785799322578 76779723993056878) (.w4 73256330203695614 359908367084750562 243275118836521774 193027312921675662)) (.seq (.w4 129831254306524858 327005282969257510 199643259093456422 55943699239994662) (.w4 633535630999562 40462042979304578 199082065931213442 348965725864008370))) (.seq (.seq (.w4 336436992548831715 242986686108339582 117029304559180626 129413620497187974) (.w4 95353228304393126 183733424799811182 246227741550384666 365569339090962091)) (.seq (.w4 60027006298301078 73263159230925318 246227745744815842 91129291429545643) (.w4 117031324132509358 54823335782450506 193022386809539922 249887341474285226)))) (.seq (.seq (.seq (.w4 242990779330009942 55945043771983906 634450459033610 40039817598141570) (.w4 238762383798371670 240456074357578230 16962696434098642 44976710814729298)) (.seq (.w4 381757560541091370 258753575556422870 376262450594388994 199329500178098666) (.w4 180222507872363714 96338386459496030 269585556199115786 360510060854969958))) (.seq (.seq (.w4 91551812875920110 257764539103512610 106616569737977034 332186659806845606) (.w4 117307164087748206 265080513272683898 278874994686760482 248483037429826394)) (.seq (.w4 259316744609667982 125477501864189086 240456074102116038 55944283358692694) (.seq (.w4 351863048306702 40322529549157502 363180375235036242 252279642594552262) (.w4 291263557569677346 381758363743754738 258751574096282878 25410819863288298)))))) (.seq (.seq (.seq (.seq (.w4 365713700385040062 240031628331649294 243302727097034907 41307567419753633) (.w4 55099914486225454 193021952786235586 60589217632426754 304632381707846830)) (.seq (.w4 199637499691736062 348966305592187370 365569339090967299 183735258562634390) (.w4 212328167317222 60024983326359554 246229283468287202 304629547209136978))) (.seq (.seq (.w4 199075069482965670 60062478494013930 15412049924129257 14710999746805766) (.w4 364872940370994710 90284930823559982 73263159230924686 199080219092130470)) (.seq (.w4 41273101454350826 17670313647080602 282813277798728230 230465336081842766) (.seq (.w4 364904246310541726 58478722146568393 356144681924760578 6825770455597470) (.w4 44967360812097434 252418954087437866 117029304580017738 235805681100824271))))) (.seq (.seq (.seq (.w4 277472584999437886 316591782643832134 117306661811194494 57915450084494318) (.w4 296471450119907478 242990779330009942 73261557406567382 44967519680273062)) (.seq (.w4 252418954087437866 91129359883898350 118997241490548414 57633786151636362) (.w4 248483432461568238 257768181266193298 364864406104778902 193021952805634906))) (.seq (.seq (.w4 243268809630615210 44974516199301586 233419199842555434 94477464218310350) (.w4 266488399272544102 26680918886123182 364867786403546954 91835100259616170)) (.seq (.w4 27797361379446378 71285721855230526 66217003303905034 95914589101426706) (.seq (.w4 235808593088545802 131100172364622018 199080601357982514 199637499489888410) (.w4 252140507195708606 240039307708013754 205413496265187414 16995943675665414))))))))
def a17 : List (Nat × Nat) := [(1845,20554663988584718410575360254534984500791973773342),(2710,1483636042636528378556689850490036935639984984234773430288),(2414,16836041416304748526482995603268809312291223270158927749970663733305446768010737495577728658649995508352140050437),(2556,348488193937523961987454553027545638961210),(1714,90674048666054812131237893),(481,4564074537001870488418332569591838),(2712,21468314412554055644125724417866897975671708450846),(1863,737774711932818216232799338642322759450796),(2598,181107915249374753306723617561333692350601679538995216),(2592,11751985114678876366229614417193830867596662335317781076262917),(1971,686051791998554007013245770206166133604424),(120,104501291503745380459309242535972609385380698914840225990666600466)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 348970252491627733 65513681112826339 193449190588490214 129129185133701654) (.w4 93811721586025170 43136565328055798 59607306482552390 129692346672816894)) (.seq (.w4 66642063420361690 272258670592853854 126877081368070030 88351890572515734) (.w4 55381127519208777 327005283223930058 193871471686517842 180637921448498570))) (.seq (.seq (.w4 291263931115053522 205413500560415134 46374228626447366 353550987100446) (.w4 40462042979304570 184122515631574606 360186358967249326 252279642338959094)) (.seq (.w4 205413500560416854 184692088424569862 116854724820019630 56653000274807622) (.w4 30197509295509198 88316714616822530 17951969254385050 95216197321949194)))) (.seq (.seq (.seq (.w4 117167478881454410 119699439395079846 58760424927069814 249887277036407614) (.w4 233844225563368450 128852577495488206 295620853148361974 88357255110004366)) (.seq (.w4 179371284023943701 230744624929510794 180679453891303926 205415253035783777) (.w4 15129805178248198 305297089268488598 75089087353914958 131946908043904238))) (.seq (.seq (.w4 66788247158990046 125470621501557722 221321894497990 107312882522457206) (.w4 119699439424965838 100840178031068790 242850162111617866 291398930548726514)) (.seq (.w4 127578857523842638 57633970779135654 304637376830316754 379083750009539358) (.seq (.w4 352185239013042 205413500565128314 88356846984829958 125751606672297209) (.w4 187256693909296338 64114818795637198 59182083205045926 259879711770478182)))))) (.seq (.seq (.seq (.seq (.w4 363180375345663630 73261759221279174 233842378854309974 61995639097202382) (.w4 334745956539898614 259742685082092002 272232571439751634 59182319576221542)) (.seq (.w4 365146310547015286 359375932012174658 128856485868277230 275354852384642162) (.w4 193446471684007154 379085313543440418 242703690836940494 370748697028922142))) (.seq (.seq (.w4 275354852496313934 68190300352981131 334325543694961506 100841530811687122) (.w4 64670845195716198 291258467869468810 242703690836940494 365184750506806046)) (.seq (.w4 6827449709430293 294499338643508902 343753082794347898 295629219769681510) (.seq (.w4 314763402156385566 365147474546330486 129549345557381978 73265345471784934) (.w4 100142129693661862 182582675083429554 60587697214661502 282647205397726382))))) (.seq (.seq (.seq (.w4 192183201742914398 128573902942442622 243548965991031374 82686137103878794) (.w4 259874862524466822 65515338853189478 263256973361614486 68057800844320314)) (.seq (.w4 73261561652644394 205413496319053334 44832301233282054 115337646697679506) (.w4 59892822927674626 119707569752312298 117209793044743798 117169875429692493))) (.seq (.seq (.w4 71908833398019 315755780038663098 117170128948368778 64255556283999478) (.w4 72277125105256222 58196757528774710 295627136925501030 240030022155313618)) (.seq (.w4 205413496400846934 100142129693662214 331693725094577842 111817220944759545) (.seq (.w4 275354663518145282 91560467460851714 242849942885959714 193974856807156510) (.w4 119559612467709326 275354869558610778 278311795754734670 36521393277437054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104921878571719214 252141331601099618 233422012940360706 62002566835673586) (.w4 304633618923588382 254393873557202622 56647047420249170 252418954087695534)) (.seq (.w4 775337264121082 17248101199053974 184585846754321174 252273504830688362) (.w4 205413406068121686 111851606390938630 50606382077379061 111822104390867714))) (.seq (.seq (.w4 291264635314572878 44826730669741774 102109104509460567 131100099350170334) (.w4 102249434140189982 64529905843637042 331651845097981742 242703690670090694)) (.seq (.w4 334755199550950174 259742684874349222 377537608993545402 46233903701468371) (.w4 56796946036884902 193730734198166922 266631129795043415 38773502346594954)))) (.seq (.seq (.seq (.w4 127721428913030194 212925151772986 301680523725178022 243695849536947634) (.w4 272267161990270630 106753278367565678 294501597546881114 59886006833325058)) (.seq (.w4 64531413430898042 58196736047778450 101122962757584486 249747694910776534) (.w4 259453569232741662 133071124299457266 376263043399754962 73261759221275646))) (.seq (.seq (.w4 252418954087697942 100142129693655762 240028304245327538 377537609211783778) (.w4 18060551479306322 288873081550603566 106752281995185766 101262416097512042)) (.seq (.w4 65515338853189478 351640923585455390 72272353397253366 83671711847221738) (.seq (.w4 57633777505601590 240036808214259702 332775631702927894 91551971763357582) (.w4 17216727639595762 36525301681291778 104922784938271902 181907136094867086)))))) (.seq (.seq (.seq (.seq (.w4 275354852384645210 186128122289530098 126882170887285190 62001995628616086) (.w4 187816018696936178 41275141771957462 17670296467211418 128845645199253022)) (.seq (.w4 15595079998575666 102529341269674837 295629297096265358 57635078920801606) (.w4 15553466060834414 42152606604922466 252142693158421902 205413406068115490))) (.seq (.seq (.w4 100142129693662214 126915761799759538 42440661367854249 187538254540899918) (.w4 294501597546875866 64531413390795778 57633777504945774 263534032973268390)) (.seq (.w4 104930000496304338 125470621520436430 187819892705660438 60316229678213094) (.seq (.w4 376262192887565086 73261759221146066 230746145391061482 25410819863288306) (.w4 348970252717721314 71285618862883299 62006024198235374 91975764816628478))))) (.seq (.seq (.seq (.w4 71259515094375078 380916227876916362 105205088709716122 259732927048384994) (.w4 258755169148410534 36634859131963426 34552331363614738 252132737289102302)) (.seq (.w4 62040697393977826 33147687981884197 36521393291862666 2886426361010734) (.w4 61999178239250266 365288134871030402 73261561652645370 32169526455114210))) (.seq (.seq (.w4 137015648240599150 107597527230777578 96195845019076770 101130169736037990) (.w4 352203362176665214 304630590877275850 141346243386213630 238772296640171502)) (.seq (.w4 141090395381631782 73261561701541538 32169264580860390 137015648240599150) (.seq (.w4 58055990009203698 140814980493941854 91983460319995582 100561254117477858) (.w4 93693722 0 0 0))))))))
def a18 : List (Nat × Nat) := [(2169,42205808438057024205068020726509297711),(533,742816011366234052684698460165),(1845,2509114256419033009103437346491124475199225886),(440,318538525635065402517363217078074349051915),(714,3673291950837256728710922566961533574996631937482063067366043494360623152781727088656)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233424134777146153 140845277285781410 130535556228122145 141093646502397250) (.w4 125753217320422374 103382060004871886 317155892201327154 384857453254483150)) (.seq (.w4 73263159383630086 141518951537905462 138278480288852667 357554870231173110) (.w4 125897244691991082 20486588255873291 304245530011569742 138286060953079569))) (.seq (.seq (.w4 328553391126421958 130263826334810970 73959669785757922 114211806942398578) (.w4 141512917070448230 72278160150568042 257908948665566838 140815264054321850)) (.seq (.w4 352391339639070 205272763076772986 132227051695443618 103241846318468271) (.w4 125893168831473994 57635706018401966 242711095248233018 114249920514035618)))) (.seq (.seq (.seq (.w4 82402965843939185 139543798876546994 30189116941209482 327014547213979242) (.w4 44973322095101514 141521004242999794 40321301203322362 238762383798371670)) (.seq (.w4 348962783762651638 10767150444744575 20759241584214574 25685264033808691) (.w4 10770637941444466 315464534321729286 56791624689589614 30196701781231126))) (.seq (.seq (.w4 103234313148108682 141093590660222446 23574970305809582 17945737049342154) (.w4 70383795241278 40464637095116818 58759131934295154 309977408553944146)) (.seq (.w4 205273128144280054 255657518363516010 252135529020074682 247772529468447746) (.seq (.w4 107314385782514362 131810066024303994 349525849671279058 376273196608720742) (.w4 69499784270519510 125048065460218461 57635276458757038 304630316073296442)))))) (.seq (.seq (.seq (.seq (.w4 349525849671272482 25411013187407718 306422817512172010 141372535824122682) (.w4 110981708041988703 135752953439390238 31034246251227538 356839903992414798)) (.seq (.w4 73261566001488202 44406678459453238 58197079666000730 135709511127074418) (.w4 31315721447877214 20758798859833178 323074284074501274 252422608890823586))) (.seq (.seq (.w4 138697282374274870 348962916710942122 13301400147241363 36522488477712394) (.w4 233695413529944602 252135524735986066 30189546436497206 141513101596099014)) (.seq (.w4 42443731312944830 141206313041592910 73879922878394 80580799998928498) (.w4 356138638866058830 32732892931885598 252420384397000814 138697716086017846)))) (.seq (.seq (.seq (.w4 346257994912045670 79448732664269042 138276315413286830 40463735410859414) (.w4 492591959048706 235815035539489802 244117761557070582 125470737502637694)) (.seq (.w4 110971997094481842 121810669209853682 58196710298814398 255516853705180770) (.w4 73261561652650214 44405806581878582 57916756008439722 141512466037939530))) (.seq (.seq (.w4 266771111407849354 138707461456601554 278312602086123198 18086002173617914) (.w4 69739142774722482 108586168538039310 248056955308153718 255938997587871730)) (.seq (.w4 252279642442636398 367962469137319970 356703435677044366 263814189368282022) (.seq (.w4 140815268349287838 356744998109259470 91983603272320997 57915677961162210) (.w4 69462091711585610 138707461456599798 258746647866583494 138739905860012066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 321940292517168949 114808841749733618 95782961223501697 175997836584617242) (.w4 189750722241037898 162343306341066530 96337716643564174 57915235321972666)) (.seq (.w4 80859775243454462 336577472314772147 189787017830271330 357407805958727458) (.w4 47641042198923954 30332976927020358 360219291636007770 252137298551440970))) (.seq (.seq (.w4 17944371258394106 7108473670403638 494047978389522 252279084187452542) (.w4 38915287957705610 191580309692945962 12461351799032174 268601480354408378)) (.seq (.w4 106753317080601602 117307589293056934 57916815884618734 122234217395325610) (.w4 118433351785188746 247775905312737834 118469609910375962 356138269538323837)))) (.seq (.seq (.seq (.w4 75087408188690086 183733424849748274 87054332429178046 95916178257415422) (.w4 58479357780757542 356280673474514302 265079387957561886 56791624602424866)) (.seq (.w4 51158998623132982 45954619021661550 252137302841558098 186836577312245794) (.w4 46373614734612978 353550987100478 633535627986042 40039817598141570))) (.seq (.seq (.w4 238762383798371670 175999928039971318 96055553113953818 91980429119392770) (.w4 114772553575632354 246368479050537814 255798195675013218 360788353447173230)) (.seq (.w4 376269232404244582 73261759009989074 291717861920680426 125892172543764685) (.seq (.w4 127729666968168655 37229027928903270 50181305118688734 133352599399634526) (.w4 365285793886307346 234968982783066130 40322529633442322 233273368571354958)))))) (.seq (.seq (.seq (.seq (.w4 199083100842432994 252140507009586786 69737661245627394 348960374105246706) (.w4 328974860731587095 252420384397007490 20764025062663870 130543896890779766)) (.seq (.w4 334325917550061194 57774506417134718 96195845019076542 101130169736037990) (.w4 44411974087149182 20764385660996138 325183843339544418 245984594685795334))) (.seq (.seq (.w4 176003351025488661 70870106569120590 244820276531240166 73263159466856090) (.w4 77760187526612582 85500547523217014 96767277533300358 234962591925208686)) (.seq (.w4 131565115633765918 286472297912927725 50173140120044578 32587847648350726) (.seq (.w4 235250415112627182 173988883894043730 21041180234156430 32026371022324254) (.w4 232294309242930142 80864139201021918 95492836347023002 127163491218294718))))) (.seq (.seq (.seq (.w4 57493022871857358 96056619411639438 352205900516230794 255510681837309258) (.w4 32063612468535762 183743114168701445 233138854579607078 57774506471394946)) (.seq (.w4 58337473576372158 352205900566436374 255510681837309258 323600994213896658) (.w4 191584376955410918 307020276271483278 330983337684706494 130684960894297737))) (.seq (.seq (.w4 179235275549909998 338265021039716426 211108423075202 95492836417020234) (.w4 58479512659494846 234962592155108986 57634937433951774 107597303908861538)) (.seq (.w4 58901570245953142 133359518610294818 138705696123719158 377529087995747542) (.seq (.w4 47077387028375230 23578827288150182 74318047152550 36110240495899066) (.w4 235809593801516550 176562294083751578 232012842856158110 32056800556033422))))))))
def a19 : List (Nat × Nat) := [(2711,34714276950368965745468491482053751361439042502660),(2660,21376401831320804894320640898064872772915832143876),(985,2509114256419033009103437530958565212294742046),(815,40047557442602205570158694247250526224),(2072,21468314412559040492506264665713212785740921438238),(2611,1887400334075701403112302101274942218716236388103068523409111566565472),(1669,5874008612173142327323640523615548289205805123142160871283611658563096428500807172100),(2299,1806533243467167425897610975422061615075409924),(1747,808883153744677393255416461429303264298967504146458800413585411522564),(503,103677735627328528940686891343655493311093338325500961379810656260),(1273,220524077571675711168367169993056846987268),(2351,2305148682391172395592783720556563857157789754060819726383),(227,1551632002393909198951276630049139051871105319705433180004550094404058546514542345587489681348397410245284725307595306277088964029234914442085885531758010679300)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80298436070409101 234962591936350874 57634937433951774 107597303908861538) (.w4 73258095434074794 352205900471675370 58198604576267450 304634220145215090)) (.seq (.w4 56656679936698046 199500996974680630 252422609054145358 20764025076295358) (.w4 90152684409399414 130535964264696454 304629087451162766 127163491218295450))) (.seq (.seq (.w4 57493022871857358 58198235044056206 291680242149688946 352203362190561126) (.w4 25414638138891478 193026784763216783 342485564974598659 31034246293561862)) (.seq (.w4 371485184006095438 179235279583512138 30189546549486618 38923271357834942) (.w4 233133184964174362 232151858063278622 90143282877110730 69737875993723790)))) (.seq (.seq (.seq (.w4 367539831561716974 113084326441323182 58055990015757494 138705696148753066) (.w4 259741783153379362 348959377970240698 184728405421360015 32167761008984142)) (.seq (.w4 34842451929930370 199641524046731750 252420384328975246 127163491241887978) (.w4 57493022871857358 58198235044056206 291680242149688946 352203362190561126))) (.seq (.seq (.w4 377529087995747542 81755806082750 20767414566584526 183737745512536558) (.w4 252281871565790030 348959523688881158 364440359763876687 245941510971298698)) (.seq (.w4 2893779535174479 233138768398844354 245944853492733058 91130309213889562) (.seq (.w4 285215010932330086 125478618577962770 234962591901224646 252420384328982994) (.w4 119700148309525202 57493022871857358 58198235044056206 255510707642369650)))))) (.seq (.seq (.seq (.seq (.w4 73258095650872534 348962483231595706 38220985010783119 342495752637057410) (.w4 191615544558684410 30189116869252462 199497118774010958 199080309140036606)) (.seq (.w4 199637499762771026 11190045566114282 40321301203321342 48063091371999434) (.w4 233842623352078350 339856499591420930 129692381076066821 236657334746949238))) (.seq (.seq (.w4 130535964184879018 339814726642378894 44966858037985566 233844796753779330) (.w4 32024790352337394 25410815660730822 69738339690161946 57916429561171274)) (.seq (.w4 57634937433949802 107597303908861538 58901570245953142 138705696335797342) (.w4 127167842219788322 340665489783498430 1341973389839918 323768221950741034)))) (.seq (.seq (.seq (.w4 74438405849146 41458338220277778 234827674300122278 42574982199053950) (.w4 252140507032913294 58198235002374178 32721957858117234 325703033052665370)) (.seq (.w4 184159970645312706 278881905322953250 63692417412179498 133071124543508094) (.w4 304632368993469626 95492621614521342 58055990027029490 16121720460217886))) (.seq (.seq (.w4 362154051126625186 86061015223569966 163196192401719374 91558934019511314) (.w4 193876307948801614 51018995289629514 46523234227523222 36521393262363810)) (.seq (.w4 323205533973289518 304633408190874802 238486930600303614 348959600971941114) (.seq (.w4 236235079300326371 71315834214906 50033463505790138 304636629684917798) (.w4 95492148987111194 119699606898804670 58760424735704694 58337473576371842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 32721958037822558 348965880434205722 54264719374459875 46523234227520938) (.w4 235806776283825314 252138325041284054 348959601179040358 193032892210913931)) (.seq (.w4 343761887454765706 365288134667739050 42864428720524782 119700148309533138) (.w4 57493022871857358 58198235044056206 255510707642369650 325174965543307298))) (.seq (.seq (.w4 42900399169805318 131379616038982177 34841825104438450 199636215466623566) (.w4 364023678262683326 33250970136151634 2752629538488322 233139348424295490)) (.seq (.w4 28922074873571006 2894286426936714 163336307211305550 252140506898308610) (.w4 80292500244732934 96195845019076542 58479512399185510 201612544512558714)))) (.seq (.seq (.seq (.w4 341367395910984027 184719364416537166 346435045035016198 63692417552160138) (.w4 300410338731829390 201613566714774706 16115441036498474 252420380082906138)) (.seq (.w4 336014406406973210 367537713977952958 113084326441323182 58055990015757494) (.w4 73261660256930474 44832168084704798 20770093589964478 75651898968218234))) (.seq (.seq (.w4 264938328314421782 296608180234553086 362190617321868386 334324057820437242) (.w4 130541762451414222 89299914268679170 58055990019819682 57493022853105718)) (.seq (.w4 58337473576379754 296643394815727130 34132764378996073 131380599337322954) (.seq (.w4 70618988418112514 36663148692445741 41869409228751818 79450235667684714) (.w4 347130945906740322 80298436070410198 58198368153831914 348965734288655986)))))) (.seq (.seq (.seq (.seq (.w4 317998981479172055 71294352561478 70587605268242334 125756928227877102) (.w4 91560957115173374 101130169784273562 238483554575386238 119707982317290746)) (.seq (.w4 56648125452329426 370778520470882554 113093788386006566 58901570292092086) (.w4 96195381325796906 80292972690736742 255510681837307838 55951283169896126))) (.seq (.seq (.w4 492592066134394 26670868621230622 15984702411711386 162344028039742298) (.w4 56658154325485062 252142693169431950 127158448960120602 199643259066980986)) (.seq (.w4 32019086635767322 57634937433948882 107597303908861538 58901570245953142) (.seq (.w4 138705696335797342 348966499026012194 51020120859905059 193032037369446854) (.w4 365286094764582442 199076512444648942 44826198076102186 25412413134674554))))) (.seq (.seq (.seq (.w4 367539603798566682 113084326441323182 58055990015757494 259738832327740074) (.w4 258748108000927842 236938756820019690 33707747301327790 335167606271574074)) (.seq (.w4 348965716993049022 317997018531267007 302383206072780050 342489584948543566) (.w4 56647318121285882 44122265764568062 186834730285073314 2894830508680894))) (.seq (.seq (.w4 41874954180689938 346426588244412962 186135818855055822 125478618515709866) (.w4 32722756682847446 34842451930977254 187819880025101514 376265555650745130)) (.seq (.w4 25410819906806226 69738339690161946 57634937433951562 107597303908861538) (.seq (.w4 58901570245953142 138705696335797342 348970123867785250 234961355223630735) (.w4 235007070787802006 63728821378421733 0 0))))))))
def a20 : List (Nat × Nat) := [(640,18636376203685865701652300700921563583805361602564),(2403,56204022276773173287066715950524827712306188583251795827819972914108073885343502034911236),(1659,190084184040138163139482753832955852865733285028061198),(2414,3771808459576395521092105479364547701009965386360976107944384880068902178977971300218907847163909),(302,394197796427554623647961032332932368658305457227596649077756386686359995589536479319901192203),(2296,2119556333578742160677094223769028615433750031176972298129773480076792457665815644406526618222596),(404,2372493185098613944673603362605908715132694844168666488904),(1920,1250619636625505391839594550276661744545639371327683018763),(2134,119139048715003545849348966393203816507610677397015073570633066648859790755845485302548671027536689655009243742453771),(2634,2576175539132138794016209524596741),(111,11751985068280674705659370788487304982271408530046331025211403),(19,56204022276770006600079574711027252379259683623672341385866569804366199081229724541894667),(227,1557183853327472093617330308662785723910706733762149351454),(1669,717042066915666788003374087355413609522193008196064559482862751289440481994727428),(452,14799120330483035552901233513128991446528589611012)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 63729547459364625 19070649131008561 47077615425749642 176560477145993590) (.w4 129410759880280486 73265083628981750 232153576102107586 307160756179474895)) (.seq (.w4 90143282608931358 342489907184081358 364446853714346582 95492836196162558) (.w4 96195845019076542 233133021756196454 63690798245675998 174279318172534346))) (.seq (.seq (.w4 3448951229196134 20768870810714606 43002391752151830 323344647981016247) (.w4 633333779866454 46233693044670470 352443284689192002 55807711975245298)) (.seq (.w4 18512208892725658 42996730811720526 173640268625544778 171349848529381433) (.w4 46514751662394906 235806776283825082 125754334043637138 233133885333514314)))) (.seq (.seq (.seq (.w4 38353433088296134 55486926561416094 349804708836607534 38356284921939350) (.w4 342493540726414126 364447489486300342 34834472005207626 73261565947617746)) (.seq (.w4 64812527597725466 58197156964534206 57493022871848562 101121648521316178) (.w4 44973425096984190 362901713525442387 20769927291145718 300975796950863438))) (.seq (.seq (.w4 310396537053185410 354873564831097990 3880603967627934 175998317607323210) (.w4 252281244684060498 69738339690159110 58479512412948382 367543121317660282)) (.seq (.w4 113084326441323182 58055990015757494 138705696148753066 259741783153379362) (.seq (.w4 25404489241795770 111263250651915966 337527077919857490 107596045648602398) (.w4 101130169736562294 337601847759799934 91138744632288885 336436992548866298)))))) (.seq (.seq (.seq (.seq (.w4 133071124517690194 111960389369792546 255510681837309258 302944498448377211) (.w4 43002589108175762 202176520963171354 65936868542583714 252142693300115990)) (.seq (.w4 80291512583396354 96767277543656090 32028080133703278 57493022871857358) (.w4 58198235044056206 255510707642369650 138705696421906466 377537609210862806))) (.seq (.seq (.w4 323204940380743358 325174085194557210 323249475973618694 201612621828923737) (.w4 16115441297593898 352203267935895662 57774506439025998 57493022871857358)) (.seq (.w4 58198235044056206 255510707642369650 44832168084703266 82833582459037374) (.w4 129556849094370794 12602504810957310 55808927736734590 217602382824738)))) (.seq (.seq (.seq (.w4 213853008246937494 215968249528915922 217516413442136070 219064577355225142) (.w4 220190503032658886 253822016811767934 252420384215735338 220504383386098078)) (.seq (.w4 33848484824685101 212384017088530 252279642557580438 180180212395219442) (.w4 46097375330503054 316316195944989534 128570423710653494 362895451463163154))) (.seq (.seq (.w4 219911622097184978 327010587244300322 238486930600303090 80855415823735806) (.w4 199642202808587366 266457962113866218 492591959049782 235806475669668874)) (.seq (.w4 30188679066624922 252279079974667514 348966297033054822 209916391496263683) (.seq (.w4 209212725528827758 208368330662549378 212027397984950378 337952365680204410) (.w4 46233967921791502 254250023229128710 199358575905414206 367687763018587410))))))) (.seq (.seq (.seq (.seq (.seq (.w4 221179960393927210 222160892296108178 223990535480744122 225257211532089574) (.w4 227368329693567246 260300914855319882 328840011446294878 242990255309789362)) (.seq (.w4 162347683106593582 80864139076509758 229338074670374138 207237237998692650) (.w4 199642202649076814 233420256423254150 323210649461791130 237783264440162630))) (.seq (.seq (.w4 252138179323435542 205834862596529154 95492836151598086 61575376377153330) (.w4 82685531518338974 98734776281794182 32028080395329758 57493022871857358)) (.seq (.w4 96056619411639438 377532545271662218 119706135406913306 259738832326952566) (.w4 302911295175205330 252136680251791778 34839647316286466 348966305703723922)))) (.seq (.seq (.seq (.w4 28930098914042275 181908883827656174 342495507673317378 41317132307465370) (.w4 2751427132466218 44131181985866146 233138768401343514 263958873904449098)) (.seq (.w4 187678708674139326 367536928259383518 72272151366273850 69738709046463670) (.w4 57633786129877226 57493044311950966 376272423511590514 252420384328982994))) (.seq (.seq (.w4 377530548284621522 348967503825935574 255652708061447055 327005243465243750) (.w4 339816753873618506 38915287989951486 353551156322922 252279084187452538)) (.seq (.w4 348965725765704066 284926281715983803 90294006200739722 255938928745450026) (.seq (.w4 267332626577164078 277606471807208838 61611664731217058 193025161219482385) (.w4 183733424612910634 119700951331576298 258050055685604982 275882541787320006)))))) (.seq (.seq (.seq (.seq (.w4 342495280371141574 339814494654630430 68612461459084826 95352098704526726) (.w4 58196710284265474 277614103923459694 248338880968072622 249880641205115642)) (.seq (.w4 252281244556010090 255798255851472930 233420136211749994 342738385043266038) (.w4 266066208389269126 100277949493616862 258049991240650234 106479130722602175))) (.seq (.seq (.w4 60873918215432194 95351742480850218 57915252487424002 255651883376910034) (.w4 255938928915717282 233419217022426278 180184124860733130 130536342175549542)) (.seq (.w4 332775988415497830 73256656628811750 104927273034782234 15981837473719539) (.seq (.w4 55953307251180378 352249614107946 248613887757582350 131105090258279310) (.w4 42156484993424178 252132939458225230 255798200016903170 233701611188460650))))) (.seq (.seq (.seq (.w4 186835108244691446 348964866804225562 50877866946761223 17670176208126874) (.w4 15412049923607642 44973322134553166 199681961160939050 336155182690409865)) (.seq (.w4 343753173138213830 91138126179278122 111960325042276602 72130872735893406) (.w4 277606463214126894 257909249287462318 230465512242748518 199499218924673438))) (.seq (.seq (.w4 278703570870933994 77901126899149010 122232293284972782 80856468383141258) (.w4 18086002315957350 248479622785073166 102676117610503058 125475629387288206)) (.seq (.w4 114777497136207398 233420256404511482 32025653614549378 252279642594552262) (.seq (.w4 377530548284621522 348967503825935574 122797489733927823 107597260969158006) (.w4 106610423639645394 352203362214545010 328044234 0))))))))
def a21 : List (Nat × Nat) := [(452,220524077571675711168367169993057719566340),(332,2262152007020541596244184434082242452433037556091674247197),(790,380176955338830925408275050623708226072625057335967852),(2398,7013026996217640634866337432195033457279359045599434012566449649894293534),(242,175118406415184849044701204756824971062006058867343365),(2560,1557178612382176848222921972793884571434911148894289371141),(2152,2274896534327918345131448494243065431975018500),(2103,990424877510840116645362458640),(227,23203847606889487707873140404563798871582341333022),(2502,7068247706978330576770380151357190131954847813209062150916548938049831008)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 22563931854808857 129413912491787578 94649918815800558 246785653609276198) (.w4 122797210415076902 199076619954103710 296041858696413854 113227091101024258)) (.seq (.w4 100841316012067818 44826004618808330 57915235301787270 72555877104949806) (.w4 131099171640772618 230605416486476274 205277139492346242 257909253752560806))) (.seq (.seq (.w4 105205088709715738 376270576467513034 25410815611838930 259742556077759674) (.w4 323881047796158310 70667273307630 323943413619960078 7250160431469945)) (.seq (.w4 55672986397019694 193444599041956494 323912949489795186 162772828846752654) (.w4 252418069294552670 383415414847114914 40048966117171078 70375220249638)))) (.seq (.seq (.seq (.w4 284367841238385954 348966301340739426 128283146213042019 13159550032224790) (.w4 351850182018342 354736125849175158 15271334195696154 44410380834898510)) (.seq (.w4 371337909724161015 346858047859262302 128847650991966834 63443051549232846) (.w4 286472297912927725 38914909861905442 95070812811199391 289854314144531266))) (.seq (.seq (.w4 71779690684950 32590201383878662 182299078676120814 29349223166577050) (.w4 46381727925079654 40322512332324866 44410376574933634 86626563642269743)) (.seq (.w4 352480997568088718 47358350669612514 127582482462343350 292525538878622350) (.seq (.w4 86627980728011818 11188821456913790 351863048308218 40047029054675506) (.w4 238771188518421634 63828318857140874 323912958153918218 376264469287210542)))))) (.seq (.seq (.seq (.seq (.w4 131810912314137598 96764584821727930 325175322025594574 161470969781623814) (.w4 44403311375621946 50314539283154699 53411811863106638 129841669574034290)) (.seq (.w4 252422609188889818 67203956825721498 85500311299491430 336999938158298758) (.w4 58337473576379066 370633530750869970 96766444379246110 80292942626227822))) (.seq (.seq (.w4 255510681837309070 19740484987460482 20768342295248898 232294309227729686) (.w4 127167631566767990 96764584821722830 80292942626227822 67245132628952694)) (.seq (.w4 21045174742618569 161501243869309338 374156382356473070 49189287655052266) (.seq (.w4 350613770074129954 193726688198983886 307300887803659638 211718317474166) (.w4 236235053461995530 238771188518421622 49476930483592194 235288545875394562))))) (.seq (.seq (.seq (.w4 193730974593391237 374720742050694550 325185303411230190 348959957674302462) (.w4 20337510105524635 174303961343001402 128575131179225530 91834052517103826)) (.seq (.w4 80853809775840874 58760188521025098 312799352291657346 304628073863514938) (.w4 133352651064804590 57916429478994502 58197401781077610 27481282983167602))) (.seq (.seq (.w4 23152152227546670 190489627176010462 21044165245348234 93106432218302666) (.w4 7248867681962546 4016939339678146 325183808934578426 74948109327734382)) (.seq (.w4 44412223263677446 308711750307359014 57774506439023490 58055989990328326) (.seq (.w4 316133871686982750 12606512883240542 30332843909649750 281827415549349482) (.w4 13159562942154114 15270097195696134 44410380834898510 22026109537325982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 190354666618159914 180784594847868038 21040973960252986 281263872804587722) (.w4 30195490634664534 80853809647264986 201897850613863550 74948105068941854)) (.seq (.w4 252279642656015598 58197156975418374 58618957128468082 247777769383077198) (.w4 336997679004846782 58337473576379066 127160390494264414 80864760873461438))) (.seq (.seq (.w4 318846584688806274 73258829997483810 85649003334374739 160516678517593150) (.w4 182362389445020030 293654333658824817 127720406937572690 30338530449098058)) (.seq (.w4 38923942182981226 73261557164745806 58055990004484330 57916429478994502) (.w4 309981450110436970 11188937457599994 40321301203321902 238762383798371670)))) (.seq (.seq (.seq (.w4 229761648591706614 80853808428066494 314622553198105730 163336358759565866) (.w4 57774506417128494 247770119977765098 11188937703102870 233842623351947274)) (.seq (.w4 37689474276200098 81278771020892477 324437649540843574 83670384683452826) (.w4 10631489432919158 290280005533107006 193868684378705454 65378196210002142))) (.seq (.seq (.w4 59220278454847122 193866811739678717 59184041676308594 37653426569020654) (.w4 352150821470718 233701735724549242 252142693297494402 100144900011138050)) (.seq (.w4 339398707492227306 58337473576379678 244398111156932258 103380547986201354) (.seq (.w4 242702574201677990 258192601213773070 57774506439023490 58055990015761594) (.w4 377537214152902690 57493022889676646 348967899075648606 38914141050670287)))))) (.seq (.seq (.seq (.seq (.w4 40048966119792518 252279642344457254 29071213101033150 80853809640048022) (.w4 31034246407197746 351220325747458050 187819892838961626 244394718117958442)) (.seq (.w4 317155935162014502 131810203650042022 258746647817952130 80294970117000822) (.w4 101130088394197694 242711095179806334 57915248186428402 73261789289055850))) (.seq (.seq (.w4 115380205722348010 69175316709443565 127861870362036106 11048217376499327) (.w4 310405680995696642 55670401067493054 237777513476991218 290588628919197762)) (.seq (.w4 52143791561843149 36532100614530126 29493370990303790 176419409085923402) (.seq (.w4 128712136359746558 30329312115009214 46232855500890646 252420384106414646) (.w4 32731324289221886 41597400623817695 252279642344588406 2612509685294782))))) (.seq (.seq (.seq (.w4 283937889422217754 376271598643511730 348959918803852294 19499892649009219) (.w4 70375205045538 159667580626608066 290559633774680518 52144555862459646)) (.seq (.w4 284367234801969606 36521393289626922 20767646712273454 252142693025514954) (.w4 12878409019795134 194015228387985962 79042449048422 15270539341538022))) (.seq (.seq (.w4 325174046329340014 163327210317874378 128706024574096290 348966305635834878) (.w4 50314539324310987 32028853354169178 61152386520254318 162768525550487802)) (.seq (.w4 130254781238416278 372854176165595934 15843857360028846 160240546171519834) (.seq (.w4 63826493281085514 73258761174451914 325174084998466334 313603208236702726) (.w4 132929248630475258 182607816750597666 129551651970951474 10547))))))))
def a22 : List (Nat × Nat) := [(2502,859447864793258437190148385516068644912225706586318430124132879351904),(2072,2509114261403881389643685192805934544412213278),(227,309813504061971768310878618932882295759238170163765259),(231,343040849915654013948669053529937376657419),(594,6021551054421831814968688374232090254075109428),(265,699656770428510158970115293667290389913611),(819,190086833246021816762196930849504856570749649961877534),(2463,2538120934153142811256140166470620266795845094321761165342),(1700,389126091604421663665638640630370970056387392669237262),(2295,896339315104554776407746928651),(2017,705103946755236744217348872969415697907723),(370,142241017797230148051288906643612887991247218390354455870787367908032988318449473780765449176124018065412),(1253,137922580268388984231350585590253181541878036148988691369802021249417069748403600142615554097772840227167537822040068),(1140,137922505115016255592023648475653353469242860713509059534348333739071259732372526036247983969742501673023460834672644),(2636,1210574941861971740058228601019245599957959516052822928749368880024835079553629144626245425497249266322772069886472847390)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 382852477521832241 371059969405682490 299841225383544370 348959974741189238) (.w4 128854621831342387 212517352186390 371054879861841798 310963481604330618)) (.seq (.w4 3871653266655266 371100222027408410 236230298836338153 286482842312183398) (.w4 236377452076041710 307027508877272142 50319564276564566 46232563434856398))) (.seq (.seq (.w4 299841225383543098 44973326493229686 236237320200365758 71324424149498) (.w4 323064182311026706 310403786961519790 66922477789716210 371056855564486422)) (.seq (.w4 127580124643793654 107034929497050614 107179004148523654 131100026340445026) (.w4 252422609237646750 333623672174126782 59050451105260811 333620082369038190)))) (.seq (.seq (.seq (.w4 46522418002854486 351351154758329422 236087431140934670 252279642460334386) (.w4 176415814137486070 260297822385276362 107034929698639478 107179004148523654)) (.seq (.w4 131100026340445026 160556939563179422 284079056184476061 21041497930270102) (.w4 59050451097817946 61152386576090990 232151875238693114 176419340279683530))) (.seq (.seq (.w4 346708394199155966 101833062674140134 107034929492859634 131104914038262626) (.w4 176451861677284766 129831246009013593 356841446092211027 21040475727004498)) (.seq (.w4 59050451106731402 61152386520254318 184719308831394042 176420594358751778) (.seq (.w4 130260248847123914 125753015569419918 101833062878219818 100137989387262706) (.w4 348960838155963234 253821780646462923 281827441306697750 20760134829540190)))))) (.seq (.seq (.seq (.seq (.w4 65515931817516567 10634520548313650 236375816510046538 351360737003110422) (.w4 89870456795932350 91551821463882178 50319331171208802 344884428736104342)) (.seq (.w4 131108453117920070 29069503752933850 66931750459475350 181905671214925590) (.w4 187819085513165306 252142693032203050 133352771100023814 107034130834722346))) (.seq (.seq (.w4 266771038350804806 242704854632826914 316414650878991590 15843831822096954) (.w4 193866532345021158 66922477789713426 184579683493676822 44403603393937518)) (.seq (.w4 202175563332002842 52148966939104862 107175598379706822 127581799633850062) (.seq (.w4 266771038350804806 242704854632826914 162729313594973414 229763242161013574) (.w4 304524668391332246 29488401748394205 42723120027344754 348965639895587198))))) (.seq (.seq (.seq (.w4 30330374048482495 26635470692487658 7811851889089942 327004454253039150) (.w4 230464648929811458 20196235671181722 8374187681316878 235806771988727350)) (.seq (.w4 309975686284515826 59041323071415998 307021298362815510 201612617666593966) (.w4 42715247244280186 36380651486642414 36521393277437054 309982012754172462))) (.seq (.seq (.w4 55204833109416962 47362062521664342 185985950523268978 18090499037271250) (.w4 230464648929811458 10072190300658074 36380651529371886 348966297028598318)) (.seq (.w4 306741253560500739 18089747547234434 10062985978380590 233701795665608714) (.seq (.w4 346708801919195518 310963550119726634 102535203908553702 115342513048718990) (.w4 101130139929093550 108862970615761598 107596015385774926 80293651306973674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57633794684290686 57774519553820278 255510681836652162 377530548278471110) (.w4 333481453876353778 258746647824769490 348962835338955550 161365510053594755)) (.seq (.w4 163090214155260442 184442051514278781 127724246699021442 93529147336105482) (.w4 257903683058731634 229761824800971886 205272763072059798 65518224087557822))) (.seq (.seq (.w4 127723323281056358 30332976999236938 327011944463797866 256079559026214142) (.w4 233842468910209410 55943493080520394 494047978127370 163295596443010174)) (.seq (.w4 205270551134021654 161391945279930878 182610943503704677 55381127356810570) (.seq (.w4 184719308833103494 252279642461115506 233842468909554798 40321301203326666) (.w4 348959837180593494 91553634109919723 230462604491694950 56651822450448074))))) (.seq (.seq (.seq (.w4 205277083743102998 184156732409293231 163047638142626222 128847406354734078) (.w4 55943699239993630 187221020715581450 309978379146045182 229761648686733954)) (.seq (.w4 26107230517302986 201898434721158486 93526209426170126 128848999669762674) (.w4 30189752808278643 26143360992745858 14043544810623469 360219291543340361))) (.seq (.seq (.w4 40321301203327998 238762383798371670 44972639298591222 94930083920258815) (.w4 109572993136132926 127723293043137098 55384250001559087 10072190206545454)) (.seq (.w4 238762379503273526 44972639298591222 127758477315741062 192186671857468793) (.seq (.w4 201889926645613702 270571719323230822 201471231646698026 230324774754524322) (.w4 49470668131998110 233842623351685122 26110800770964482 120789460326878882)))))) (.seq (.seq (.seq (.seq (.w4 129833170169171650 49480125911211530 44969065675161998 128851435013086374) (.w4 72270794169323170 116322615818914958 245801113696274814 109888664844704498)) (.seq (.w4 163336754058696073 17947961910171250 131807944294334474 205272638535309814) (.w4 357122173588376627 205268979160126594 25974129431252642 87330198192750946))) (.seq (.seq (.w4 25971931459816074 101544891872386570 56798810226365830 73260011086615570) (.w4 201507163400903790 161496648006435373 101546913729712586 368104374909600482)) (.seq (.w4 54818984778076618 277186170669050002 270571783555975762 252137358966857922) (.seq (.w4 17944641918142498 48063082781804086 72270794104700942 85500895455544950) (.w4 245801113696275690 40039817598147314 252279084087843458 205272655695124866))))) (.seq (.seq (.seq (.w4 257909262342495398 25971638285599998 270570920267551102 357123109995746426) (.w4 40467660923278298 72270794187016226 85500895455544950 245801113696275690)) (.seq (.w4 40039817598147314 252279084087843458 205272655695124866 257909262342495398) (.w4 357132610369258623 40468197774791810 17947961876089906 85500895399051274))) (.seq (.seq (.w4 245801113696275690 40039817598147314 252279084087843458 205272655695124866) (.w4 257909262342495398 45258094503633362 51166334378249834 278454801080058674)) (.seq (.w4 181908669086246822 187819892838961626 163047251544706098 116322143575281302) (.seq (.w4 14566731688118278 212882256232958 107316039280558082 100982238212590414) (.w4 57633232026928246 37329738 0 0))))))))
def a23 : List (Nat × Nat) := [(2370,6021515662397357992952600419727111392000835624),(1925,2832368885889201546400394829198685094283591691),(465,132386453915181504267542681),(485,4929055460607526217130745666755353743419760786),(2163,32339069164430312767088722741103623723214185013253),(416,23203847606884502859492600156533016620776032829470),(185,5152048990365182452871253247516677),(99,5664737768621040332847235590025781079871799324),(184,89462540009529290367639557),(284,37526752065348427966468216286418185072584667889864236283827505733747680730418390151900045058717988942028605560875654196740243043803419888920549519585309127869758873825640956027697745700634629)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 308294927945112193 252420384216916666 256079730711403250 275361930671234154) (.w4 230323911578033254 128851435016886686 244533621830912262 303789335642703558)) (.seq (.w4 304636470821717634 100142619285855446 107003143668174694 72131242055895650) (.w4 266771111321339502 303931877017983786 73255651781057642 304636470696290794))) (.seq (.seq (.w4 100142619285855446 317118535693443170 58065834034793458 267588805441038950) (.w4 255798195766762278 105205088709716582 291688621634684546 25412413346746214)) (.seq (.w4 259777740449848506 63684776607942369 125471312860483854 252419808759975998) (.w4 247635172284469095 114462320701938494 256638273996918030 258190475329871070)))) (.seq (.seq (.seq (.w4 81566911530470074 34834419518377646 312479962512033554 149256716067900194) (.w4 634596751253238 34555754452550674 63684776715682994 138704351862526222)) (.seq (.w4 95915336428618642 233138768458356434 252135885802379754 242005445118729218) (.w4 245101725685717822 153238589956624446 31034246149513733 275071423184834554))) (.seq (.seq (.w4 91552577641976006 146304004566748778 154041250607730974 127861870103530071) (.w4 270992617391032999 151092528050801254 154182383337282266 212808200589006)) (.seq (.w4 15834502916539934 143906940264711002 71428284791196326 252418958168623702) (.seq (.w4 242005445108762658 44970092376693466 125472171834675486 125894371407761686) (.w4 373595734255439522 91551843187232762 297733397192839366 89159404447140222)))))) (.seq (.seq (.seq (.seq (.w4 57915252481918906 258185875268111050 245385107634982562 133353475489602218) (.w4 153618797646646774 21048837018062330 91559462269292626 241859553724141162)) (.seq (.w4 153619038157609782 69877947587825146 69596455470828370 73261248004294574) (.w4 362192536152939222 362230500371143342 21048696337403985 129549779563519730))) (.seq (.seq (.w4 318702209280190518 80863919904458518 338688792362683978 95774594684101234) (.w4 64952728232987762 328412713690794222 61011812243539910 241718871899835258)) (.seq (.w4 146304111941196462 242847069638690046 125471540475530014 306424118654079246) (.seq (.w4 50314539026679278 91561072882024450 154041886277832298 119848307510641523) (.w4 78081614318995626 77761115501439029 19318946735917546 44973326493228950))))) (.seq (.seq (.seq (.w4 84517449928648382 260161190992354010 55804052700302667 77659714427522) (.w4 252132135998138686 55778567442603010 50314496099418118 89301889906966978)) (.seq (.w4 150380585515026038 71428284791335230 376265096193442674 241864759158704162) (.w4 44970092376693474 154041250607730974 153618806236450286 252418958168624634))) (.seq (.seq (.w4 309844916211126398 147008052620101262 128845813014660810 50322235630620770) (.w4 78039862902595094 101826182104419658 57633794695169834 72130159725446766)) (.seq (.w4 245096571736231026 148553124137603134 133360252936981278 125753642509078810) (.seq (.w4 260161190884086030 309520343515731666 53417017433987638 41447209648063354) (.w4 50033463491495078 112104665837274018 154179290970396370 154041250607730814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112136435838422510 150380585489729913 360221563581041130 44973017246008038) (.w4 154044317397618814 146301324516989426 264905717983419390 55943158064030262)) (.seq (.w4 15975150236272178 91552538782011570 44970092382981738 348965738682847518) (.w4 149676958201060715 235810147868288802 46093157410218518 313916670731157510))) (.seq (.seq (.w4 143908091223547746 275073600797877518 72552737274662102 89299729564501958) (.w4 242005488079669418 370774285539678938 260155826391948650 154044317397621990)) (.seq (.w4 146301324516989426 348963135858351102 95070469301635411 77901122589368050) (.w4 58478219635394358 307020963363622994 46094682154273306 328140451364278266)))) (.seq (.seq (.seq (.w4 264940883897549658 42155381110933194 233845316337609002 260301924064631282) (.w4 153901131563868394 125471308539302170 252279642594545358 242005445108762658)) (.seq (.w4 146304111939492670 100142134069232894 377529087898358018 258757355178233582) (.w4 61011811195266750 242005487967341434 249183323159562159 113613020981172958))) (.seq (.seq (.w4 17630839819405582 38210750206248494 132232712246723786 2604109620382878) (.w4 358110497178847742 131805122603984746 348963303453824722 55098733185502895)) (.seq (.w4 30188674482897682 71428284815445602 242005445027103602 44970092376693466) (.seq (.w4 205547219977310494 5841306949098502 132508913105047522 121255591975127878) (.w4 23996482770243862 55102641565533506 55811792211740186 211825651810870)))))) (.seq (.seq (.seq (.seq (.w4 15840266762649602 106753394410193754 103234313130157990 73261561446731462) (.w4 44970092376693422 131803713835307294 148556122174324846 307300312284824435)) (.seq (.w4 129549779316310802 249038316725538898 109995600762313642 56510789674797326) (.w4 146304111939618378 3874303259903230 309837632969016903 63969691785700522))) (.seq (.seq (.w4 148552883805822610 87055590904139502 63967355555088806 364167629300502610) (.w4 27654922922821214 106753995593023938 154040331678066598 205547219883460166)) (.seq (.w4 245101669695691782 154179290871569218 376265779052482686 373592362636119714) (.seq (.w4 87898633953021086 151084487956309954 261395629988712510 80855553568218030) (.w4 330242245287547162 358107460414941438 101825683920585586 64812896996755462))))) (.seq (.seq (.seq (.w4 69597408966675098 57915252480870630 258185875268111034 245378046708747938) (.w4 148549791337355946 154182593658424950 259735138952610514 258221072675842502)) (.seq (.w4 240312910256875777 369408215356611294 128847638310490209 147563890310679231) (.w4 344459690796591314 369367305656405170 71425201028145046 58760506353585482))) (.seq (.seq (.w4 91552461404571254 242005810190684358 154179290871569114 154045116199014526) (.w4 71010353308608190 95775140289776262 58478219614422838 80855819576608698)) (.seq (.w4 29066794752608174 100136958616077110 53552230327619310 55809623455367174) (.seq (.w4 27232938320665134 13441050786988798 28932276535754774 129549779316311446) (.w4 73261557266319530 130257250747879486 260305467433487134 72718034))))))))
def a24 : List (Nat × Nat) := [(2713,1569466269608161514313662966901851238540499633974459547744),(1845,306288361379276490369071829110454443573278),(1759,1058459175552704589),(1758,21376758643243981627697163661692021686331467120651),(712,348489191284486070416276230321612652683398),(1088,168383807729048919766951615101314767751171958475710536),(681,1020129090855117883604781400209),(665,1489717249016377888242026206947231161966915742623843958436892353355787),(2573,601690011178176567478083124815665572675642),(634,6110749953157773204024990983104482889408512058),(552,15895257726550489091044461013916079568907103649806),(850,132385900544388337387503670),(2639,104501994483911530732971292578426087260640531706500134659047153698),(600,12756615665912090174909506617685536236134812372543102484283397),(690,2865991522284692735847430789748178559189909534),(491,8356909891686994309325965375373340),(624,133595121669534135557972026),(807,675162756094804885058430590225508119478344),(1834,2832514543027010809811903995869041202546868254),(2624,90060349070462306359370967791334342803),(687,3367684782942876593951805107827583295882125323),(205,191582497261109713930856905920160616580376208897171472),(554,260772188821404021960050167769972510989656705020174706762922811371757407143737137208808751108)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 78084771271608489 77901122613350545 69878299769112198 15271656268794023) (.w4 96761526536044618 252274840856890958 130119226550227006 99160936088413566)) (.seq (.w4 103234922773154546 86765552916146531 237775993162113422 19914434098699798) (.w4 128848123516750322 343050524964619102 95360937793751686 69183850801465718))) (.seq (.seq (.w4 151084487709755558 242005444951874562 44970092376693474 240177571320238206) (.w4 153200167324556094 270994536348881182 369933184945164558 58478194064951094)) (.seq (.w4 358530884101277666 73258254357432006 240176012379232982 134477726136340542) (.w4 241754623228578678 71012141272469601 107464361780515086 240176012222072622)))) (.seq (.seq (.seq (.w4 134477726131097662 308437876564527990 370214466394325810 57917125146125866) (.w4 239183363623823310 44970092376695250 154178839884402294 205551635306053838)) (.seq (.w4 275357398287883270 107035547917166994 73255836326504722 148552883801234238) (.w4 149290441256667934 28792101447084661 243134317045284938 149253873871686402))) (.seq (.seq (.w4 7251951569011618 146304111939623638 252418958168624758 154182593661309054) (.w4 128853753232854766 95783150235619598 70019024372827758 245380202615999010)) (.seq (.w4 130150048362076842 299986644693749857 240176012242659602 382423496258424894) (.seq (.w4 147563336024269374 119560205382265114 19917307531298414 130112029201072134) (.w4 304633592842093046 146304111939618850 3873336920311038 15837672604765794)))))) (.seq (.seq (.seq (.seq (.w4 130151525929653970 337704291614134369 58478193883293970 245377943463601270) (.w4 130257078947093162 299956795533363998 153626395437762810 240176012242659602)) (.seq (.w4 99469275902709822 28792101447084661 243134317045284938 99432802993900290) (.w4 32731488413221070 344884591942244966 240311496969882486 97183210837842754))) (.seq (.seq (.w4 245383140549665002 154182593791336914 3881802529967854 148549194435729106) (.w4 362155124784438486 235781003399072298 36671403868628166 20196497455907142)) (.seq (.w4 27937248284966930 15833850062504702 127870533108826970 89160847512249754) (.w4 114350976732563614 56651527095789118 245518784109807034 134477726136340606)))) (.seq (.seq (.seq (.w4 149640709998062022 213754361348926 2604938610547302 147564989643293238) (.w4 153615894225291966 119705937916922506 57916077149726994 90285476391487406)) (.seq (.w4 73261561558534698 245523938152487598 100139256344678462 304633782044270826) (.w4 89619300989606646 143915023302994321 153900947064030918 153617135403736722))) (.seq (.seq (.w4 64672155451336066 146303948735580194 252418958168623902 134479345291563134) (.w4 17671967565588431 2604522199777282 343751536843493474 69598336679610286)) (.seq (.w4 130257010320022190 129556561246355566 119848462048723151 94929229153111438) (.seq (.w4 143906192904751046 99398637634919234 252418958168621986 80858189290115198) (.w4 91269259917337770 106754072927211798 95352927912798158 89583364862314094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3872662537177974 73261565947614930 100139256344678462 296471454414605002) (.w4 304633782044269738 134479375402867446 25411013187414470 80864906779929066)) (.seq (.w4 56649418536194146 95353138342465806 148551213179274862 94754094380290334) (.w4 90995189424916450 64953273701304570 58478219614425186 69878299779473002))) (.seq (.seq (.w4 143906192836201338 26116384350076930 146304111784041470 154178839888988958) (.w4 304320632560750718 78771867815454 301117230408077410 127871276032403734)) (.seq (.w4 69597997324765102 114352716183440042 56651527095789118 151082615046875138) (.w4 252135911534823778 44970092216261634 100138698095399198 233842469045997294)))) (.seq (.seq (.seq (.w4 12455853052241598 128849673999425382 321097267757908830 268319674684745238) (.w4 72130563473615122 91552491743807086 241864759158704162 148552883806214882)) (.seq (.w4 240177571320238366 242181444337212222 80862090229784909 131380127122526306) (.w4 107464361995473166 245378046538222230 100139428237744810 76352399250263790))) (.seq (.seq (.w4 343472612786773114 153618656078530986 20477938186260562 28792050105650766) (.w4 69182966329053282 74101811751095678 17664236322228154 26116384029343746)) (.seq (.w4 100136095435524130 240177571469008102 230746523408341822 134479345291562694) (.seq (.w4 151090204365488986 252279079887900958 17708388668349438 18225700163616969) (.w4 368099499963646646 282812616491730454 147565118422982494 71006652304269490)))))) (.seq (.seq (.seq (.seq (.w4 230321364535675442 148553124123842970 143069967104542510 134477726060978346) (.w4 19325200075787246 282847629194494542 282816486198550861 153905422395575838)) (.seq (.w4 106754072996283982 72130872722532626 240176012379228194 134477726129003226) (.w4 148553124123839350 324474198631417859 65239653525169086 132796065994181882))) (.seq (.seq (.w4 59463918959266474 71005570025327978 123085252328752758 100139410997585442) (.w4 260020440636002030 245383140585315554 103235008826384850 775337479874842)) (.seq (.w4 42440111614657686 20768857936570590 233843847408190718 15136974667061746) (.seq (.w4 107737804009088702 273808483764079858 338125193872221406 15133968274884878) (.w4 69182966329053282 74101811751095678 72129730225966090 242143459622453750))))) (.seq (.seq (.seq (.w4 233840037868014454 260159520239458802 296471463004544222 242845592116862122) (.w4 304630998723662082 73254638165498878 245523878026095082 259735138739359806)) (.seq (.w4 134520504108001734 123930562232001837 58760832803474118 72552393651455614) (.w4 91974128403154954 134478735408041442 245383140534459190 377530548285545182))) (.seq (.seq (.w4 90288202343095482 323066961163789942 235806776283825314 42296762801262062) (.w4 168252730634607482 114493397872879822 58196710313495538 32160287816746634)) (.seq (.w4 325181764696997998 233138768560068302 252420379955501546 73539768078111358) (.seq (.w4 165969806290260670 62567655549509266 131240862599025062 255520083777095282) (.w4 304632557946217498 145175755242806278 136307313462675498 217419470))))))))
def a25 : List (Nat × Nat) := [(553,309066677071003505899350114416474415238727825496293434),(2648,1826640888945183285898710122284637064388028826507450474638392427683978),(2009,1940320019809056919329793718403402714562281477),(520,37388715988681212203111713429168586782),(1192,1557183853327472129011847531199815143019008611511656054814),(1658,3900981813159668704069697665475764021274548920375896832087206547003216762602388586500)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 168255496509526713 348962624844664314 90004237581457899 352482105655363834) (.w4 131240862692878714 165017615037048350 125472618511271978 125894818084360886)) (.seq (.w4 129692750237044371 20768832051423258 165018633192146122 110549418555839122) (.seq (.w4 60309941662451962 80152123533499486 145180200501053038 168259078520899626) (.w4 168683859381128698 167274199561866734 238762379503273466 165022403948255734)))) (.seq (.seq (.w4 373592512981214910 64257265617801838 255656972902409478 129831258728891898) (.seq (.w4 233836133923366910 304630315999369714 145175755322629118 166567969323681834) (.w4 168677949402319646 348962444381982190 283939521509759467 166000333559235150))) (.seq (.w4 260295893884149394 58058214984582774 333485276419522670 304632557946217498) (.seq (.w4 145175755242806278 70132378493718306 354938364693162 40323152511049118) (.w4 238766000400436878 370784314295525994 242706229081218050 310931923154967286))))) (.seq (.seq (.seq (.w4 63832596602226318 107597041905371346 58196710298814258 38917839228313810) (.w4 308151927010168462 211117003703454 307020533853786722 71814043600418)) (.seq (.w4 360227181525664942 44970057909209638 233845316352154354 252136246472677874) (.seq (.w4 166002614203648250 136306501749775294 91454832586072530 345026098336178821) (.w4 107597041905371346 58196710298815130 263539968679807110 131098157989698974)))) (.seq (.seq (.w4 165024001842030590 242706950523916318 343304912667871742 80294020683209506) (.seq (.w4 108587113430845574 242851583736748858 58197400916166346 102534718723000530) (.w4 107173639929109283 276621829176593383 57633421042721302 88173151081529358))) (.seq (.w4 293371295468821038 76779650961968102 275354844025521898 95352760163044334) (.seq (.w4 242703170968946478 61161431698442790 252279079887905870 296471385687921234) (.w4 249884476564113918 133352607926920218 168677721798806302 167271588161326574)))))) (.seq (.seq (.seq (.seq (.w4 73536113063565802 145182201960540650 348967899074725922 29344571650115311) (.w4 283243534731383434 23582899040883298 46514046999396670 128985923110371330)) (.seq (.w4 158964107675239426 68479304531904982 245800366439336802 57775459925564510) (.seq (.w4 62418843539277754 44970058064403614 230605407893002994 42153667427506590) (.w4 166002335030781950 327008659045948350 165022404043151862 125754089371671550)))) (.seq (.seq (.w4 100138792663716542 376265834862285474 125894817990906494 258757393707897530) (.seq (.w4 333444161847887906 80855553506482854 166572114157965934 168258790834901022) (.w4 168677717504101882 167832510857154030 73258022433264318 376273196391406778))) (.seq (.w4 254390764797462219 308154447280184366 55804121382584330 15974991507432838) (.seq (.w4 327005420385010406 233423048176900598 125894831009108654 252135279986937334) (.w4 44967871803628546 167832510888088254 73258022716375762 166608651453016518))))) (.seq (.seq (.seq (.w4 294360254462232169 303895117430068942 281941649826981126 166003748315011678) (.seq (.w4 158964975568357150 244533170814265374 107736310533262202 259459238545789322) (.w4 317442680256667822 352150821471230 309981604636722298 252138243615169014))) (.seq (.w4 304631428254469174 145175755322760194 130259956664961066 131808219261635358) (.seq (.w4 107322012831033022 312798476272600678 242709501883782862 3983538266381186) (.w4 128709499090177094 121536229657216690 57915235321972666 73539768024501226)))) (.seq (.seq (.w4 238762379503278834 165022403948255734 293370559960552082 64248439630924738) (.seq (.w4 240035592587126022 317161411377962082 247771404344957682 131808361157299854) (.w4 158963914711669635 168262317054562962 130257697328009810 308293171554881166))) (.seq (.w4 73542899055527526 131808064799575842 110278827027697694 26108532971342710) (.seq (.w4 308287308757146626 131104531792856678 304630316017066602 242706950550523934) (.w4 344283241765735198 334045529141873046 77762605660570462 1729850844186)))))))
def a26 : List (Nat × Nat) := [(1775,54736315471488671127407671818988370645728931271947859614983390548814240923653),(649,3855417159483418832479615454297839426054309614029893673104651228196202594015876612101),(2106,99564777862445890821123485123734928416568822981330924407358537772),(1736,22107821758108989031325955594380936975966484398124),(761,5352821338145136906928058861701380406074482784),(1803,2609467602002394930194336246800803012614111237),(1183,349852480747643156231375626154801506025502),(1791,23386713758354812761346161953864902753055548686340),(2159,2698670595758072563132776536675778991544483919),(1793,191584050441144586390787553529762849088020995811958788),(1760,1617702125077261302724443983463101662800799893118680519115592555946000),(968,862822794690541032692988871942066744083930842592465516020743136329744),(402,44661946086135068816762831279796381724955750600063891376869239457098678344123614568259503602292345520086899585029612207088271068624318480388)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 42).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc85090a01b9a37306e58dc81b7636d86d58da61b1e2e4c5660a7f141e267048d091411a422383f507cc0f8a1eec3c106cc0cd417442c805400a7e14f029d853a0a721450228833605a407cc0c90062 else (if page < 2 then 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca031405 else 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445)) else (if page < 4 then 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485 else (if page < 5 then 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5 else 0x2a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505))) else (if page < 9 then (if page < 7 then 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa31545 else (if page < 8 then 0x2b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac31585 else 0x2c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c6)) else (if page < 11 then (if page < 10 then 0x2c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b039606 else 0x2d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b239646) else (if page < 12 then 0x2d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b439686 else 0x2e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c6)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b839706 else (if page < 15 then 0x2f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba39746 else 0x2f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc39786)) else (if page < 17 then 0x300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c6 else (if page < 18 then 0x308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806 else 0x310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846))) else (if page < 22 then (if page < 20 then 0x318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886 else (if page < 21 then 0x320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6 else 0x328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906)) else (if page < 24 then (if page < 23 then 0x330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946 else 0x338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986) else (if page < 25 then 0x340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a26740ce799ce339a6730ce599ca33926720ce399c6 else 0x348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47 else (if page < 28 then 0x358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88 else 0x360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8)) else (if page < 30 then 0x36906d1cda31b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08 else (if page < 31 then 0x37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de0dbb9b7636ea6dd0db99b7236e26dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b49 else 0x37986f28de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b))) else (if page < 35 then (if page < 33 then 0x3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd else (if page < 34 then 0x3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d else 0x3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d)) else (if page < 37 then (if page < 36 then 0x3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d else 0x3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd) else (if page < 38 then 0x3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d193a30745ce8b1d153a28744ce891d113a20743ce871d0d else 0x3b1c7634ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e)))) else (if page < 45 then (if page < 42 then (if page < 40 then 0x3ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b42767cecf1d9d3b387668ecc9d983b2e7658eca9d943b267644ec81d8f else (if page < 41 then 0x3c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef49de83bcc7794ef21de33bc47784eef9dde3bba7770eed1dd93bac7754eea1dd3 else 0x3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a792cf251e493c90791cf231e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e373c6c78d4f1a1e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f131e253c48788cf111e213c40787cf0f1e1d3c38786cf0d1e19)) else (if page < 43 then 0x3d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd279a0f339e663cca7990f319e623cc27980f2f9e5e else (if page < 44 then 0x3dcc7b94f721ee23dc27b80f6f9ede3dba7b6cf6d1ed93db07b5cf6b1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d627ac0f579eae3d5a7ab0f559ea93d507a9cf531ea53d487a8cf509ea0 else 0x3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801efd3df87be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f761eeb3dd47ba4f741ee7))) else (if page < 48 then (if page < 46 then 0x3eea7dd0fb99f723ee27dbcfb71f6a3ed27da0fb31f643ec47d84faf9f5d3eb87d6cfad1f593eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c else (if page < 47 then 0x3f847f04fe01fbf3f7c7ef4fde1fbb3f747ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd71fad3f567ea8fd41fa63f4a7e90fd19fa23f407e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e44fc81f8f3f1c7e34fc61f8a3f127e1cfc29f843f067e08fc09f803efe7df8fbe1f7b3ef47de0fbb9f76 else 0x43648ac143222a247749ac154aa35445a6a9e54c5251d4fbeaa5d09b2944453084f14292a78556484dd02baaa152e6aab556a24cd55e297092f1aa52535c81bd43520634d448c754ba230555e6abc8ffa9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f987f2cfe51fc83f8c7f14fe21fc3)) else (if page < 50 then (if page < 49 then 0x4600865d496a83742c8a19d4c5aabc50deaa7d5352a4450fa8e15193290f48e8a3711ab28324fa2a4a1466257d47188e9d19b2a0d46c6a0ad4bcaa174f64a2794392a5740baa895286a863507882393d8aa1b53e6abb1203aabb5086a14d421297255969471568a9b9539c928d07923c15268a0494c2aa38 else 0x554aab610fca25651749fd13c422224de6a8f556ba7a640f483f910b207144b29dbd535a1fb4810a3c924ca18e54d884153c4a6e44dc4a03d4b5a7c544c688ad4df245d53d4a2f52f424b6531a90c12a8a58b472a8e611cca581486283d552fa482532e964d090282f507c8a590db280c5238a3f51ad23ab) else (if page < 51 then 0x4e429d09458274049c09d3119d270950f68b2939824e94492a06954ca26a45e0aa051b422b14458aa411c9a2694576a93916d22ea46129c7d3902ada41f2829107d28b4444c88493e329835044a4e1372a9e042948a4d0942124540ea1e1454a133533e8d5d0c6a2054160aa2d3e0a1d54d7894e949e2a74 else 0x10e9a409))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8257 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-8257)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 2, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3266) : wantedMask i=outRhs i := by
  by_cases he0_26 : i<1664
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := outPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
    · by_cases he13_19 : i<1216
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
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
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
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
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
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
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
    · by_cases he39_45 : i<2880
      · by_cases he39_42 : i<2688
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
      · by_cases he45_48 : i<3072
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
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
