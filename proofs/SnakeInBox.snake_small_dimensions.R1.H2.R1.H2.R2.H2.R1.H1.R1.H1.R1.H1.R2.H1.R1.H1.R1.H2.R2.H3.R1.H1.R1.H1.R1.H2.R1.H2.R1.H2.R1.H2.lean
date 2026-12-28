import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3980e403740dc036c0da03640d8035c0d503500d303480d103400cf03380cc032c0c803140c002c80ae029c0a602880a10268095025009202440900228089022006f01b0062018405c0168057012c04a0124047011804400fc03d00c002f00b802a0098024006c01a00640180058014 else 0x648191064018b060c18005e017305c816c05ac164058c161057c15e057415c055c151054014f053814d053014b0528144050c141050013e04f413b04e813804dc13504d013104c012f04b812d04b012a04a41260490123048810d043010b042810904201050410103040410003fc0e8) else (if page < 3 then 0x83020b0820207081020208041ff07f81fc07ec1fa07e41f807d81f507d01f307c81f107c01ef07b81ed07b01eb07a81e8079c1e507901e307881e007681d907601d707581cf07381cd07281c907201c707181c006fc1be06f41b106a01a606941a20680199066019706581950650193 else 0xac42b00abc2ae0ab42ac0aac2aa0aa42a80a9c2a60a942a40a8c2a20a8029f0a7829d0a7029b0a602960a542940a4c28e09e027109c026f09b826d09ac26a09a4268099c2630988261098025f097825b096825909602530948250093823808d823308ac2260894218085c211083820d)) else (if page < 6 then (if page < 5 then 0xd883510d3c34e0d3433e0cf43330cc83310cc03280c9c3260c943240c503130c183050c103030c083010c002fe0bf42fc0bec2fa0be42ef0ba42df0b6c2d90b5c2d60b542d40b4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40b002be0af42b60ad42b40acc2b2 else 0x106c417105840d103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fcc3f20fc03ef0fac3e80f943e30f803d80f5c3d60f4c3d00f383cb0f243c80f1c3b90edc3b60ecc3b00eb43ac0eac3aa0e7839d0e683990e603940e283890e203870e183780dd83750dc036c0dac365) else (if page < 7 then 0x13004bf12f44bc12ec4ba12e44b812d84b512d04b312c84b012bc4ac12ac4a812984a0126c49a124c48e123448b1224488120c47e11f447c11ec47a11e447811d847511d047311c845f114444f113844c112c44a112044210ec43a10e043710d443310c042f10b442c10ac41e107441c else 0x1614581160057815dc57615cc56a154054f153854d151854014f853c14e853814a8529148c522148051f147851d147051b1464518145c5161454513144850f143850d143050b1428509141c5061414504140c50113f44f013b84ed13b04eb13a84e913a04e713904e2132c4c913084c1))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x18e863418c863118c062f18b862a18a46281860615184860e183460c182c60017f45fa17e45f717d45f417cc5f217bc5eb17a45e517905dd17685d5174c5d217445d017385c817145c216ec5b516d05b316c85b116b45ab16a85a9169c5a516885a0167c59e1658594164c591163c58e else 0x1c7871c1c6c7191c607161c547141c4c7121c4470f1c3870a1c1c6fb1bc06ef1bb86ed1bb06ea1ba46e81b9c6e51b8c6b61ad46b41acc6b21ac46b01ab06ab1aa86a619c866f19a06671994664198865f197865c196c659196065619506531948651193864d192c64a192464018fc63e) else (if page < 11 then 0x1f547d41f4c7d21f447d01f3c7cd1f307cb1f287c91f187c51f107c31f047c01ef87bd1ee47b41e7c79d1e5c7961e547941e4c7901e3c78e1e3078a1e247881e187841e047801dfc77e1de47781dd07641d8c7621d847601d7c7591d587311ca87281c9c7261c947241c887211c8071f else 0x225c891223088b2218885221088322048642188861218085f212083920e083720d883520d082b20a8828209c8262094824208c8222084820207c8172034807201480420087fd1fec7fa1fe47f81fdc7f61fd07f31fc87f11fc07ef1fb87ed1fb07eb1fa87e31f707db1f687d81f5c7d6)) else (if page < 14 then (if page < 13 then 0x267099b2668998265c9962654994264c98d262c98a260498025fc97c25ec97a25cc96f25b496725989652590963258095b250494024fc93e24f4938247891c246c91a24649182458914241c8fb23e48f423cc8f123bc8ee23b08eb23a08e323688d322f08b622b48ab22a88a922a089a else 0x2960a50293ca4e2918a45290ca422904a4028f4a3c28eca3828dca3628d4a3228c0a2f28b8a2928a0a212878a1d2848a102838a0d2830a0828189f927c89ee27b49ec27ac9e927989e327749dc27649d8275c9d627549d427489d0273c9c226e49b826dc9b626d49b026949a0267899d) else (if page < 15 then 0x3958e443900e293894e13383ce0b37dcdf33678d9c3650d903630d8a3618d8434acd27346cd123308cbe2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a0ca8029fca7e29f4a7c29e4a7729d8a7429cca7229c4a7029bca6e29b0a6b29a8a682990a632988a612980a5f2978a5c296ca5a else (if page < 16 then 0x51a146751994655191463517944a5121447511944550e943950dd43550d143350c943150b94295099425508d422508541d506141550514135049411504140f503940d5031404500d4024ff93fd4fed3fa4fe53f84fd93f54fd13ef3ad0eb23a70e9a3a60e943a40e7c39e0e6e39a8e5a else 0x560157f55e957755cd57055bd56c559955f556954a54ed530548551d546d515545150f5425507540d4fe53a94e953914e353854e0537d4de535d4d4534d4d253154c4530d4c253054c052fd4be52bd4ae52b54ac52ad4aa52a54a4528d4a252854a0527d49e527147a51e547751d146f))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x5a9569f5a556945a3d68d5a1567a59d967559b966a598d65f5969656592d647590563558d163358c562d58b162a58a56285891621587d608581560157f55fa57e55f857d55f457cd5f257bd5ed57a95e4577d5dd57715db57595d257455ca57215c656fd5bd56f15ba56c95905611582 else 0x603d807601980460098005ff97fd5fed7fa5fd57e75f6d7d65f557d35f2d7c85f1d7bd5eb17ab5ea97a95e957a35e7579b5e5d78e5d997655d917625d557535d4174d5d317475d057325c8971f5c717055bfd6f95bdd6ef5bb16e75b896dd5b6d6da5b616cd5b316be5ab56ac5aa96a9) else (if page < 20 then 0x63598d463498d063398cc63058be62f18b962e18b562c58b062a98a762998a4628d8a0627d89d62618976251891624188e6225882620588061fd87e61f587c61e987961c986e61b586b61a5866619586461898586155853613184b610183660d583460cd82b60a582660958246085811 else 0x67699d167419ca671d9b866d59ab66a99a6668d9a16661996664d992664598f6639989660997565a99636589961658195f655d954653d94a650193c64e593664cd93064b1929649d924648d9156451913643190b6421907641190164018f863d58ed63ad8ea63a18e763858df63718da)) else (if page < 23 then (if page < 22 then 0x6cddb2e6cadb1a6c55b126c29b096c1db046bfdafc6be5af86bd5ae56b85ad26af1ab76abdaa06a25a8269fda7d69f1a7b69cda6f69b9a6a69a5a68699da65698da5d6955a526909a3e68f1a3868dda3468b5a286891a216881a1b6861a17684da10682da0a6825a0067fd9f367c99f0 else 0x7371cd072e5cac7215c7671d1c7171a9c56713dc4e7131c4b7129c49711dc467111c437109c417101c3e70ddc3670cdc2d70b1c29709dc19705dc096fb5be86f95bdd6f41bcb6f29bc66eedbb76eb1b9f6e75b9b6e61b8c6e25b886e15b816df9b7c6de5b736db5b5d6d69b546d4db50) else (if page < 24 then 0x7775dd37741dcc772ddc77715dc276eddba76dddb576d1db276b9dac76addaa769dda67695da4768dda2767dd95763dd8d7615d6e7571d567549d517529d4874f1d3974b9d2d74a9d297499d25748dd197461d177459d0d7425d08741dd067411d0273f5cf673d5cf27399ce27385ce0 else 0x7c89f207c75f1b7c45f0e7c35f087c0deff7be5ef67bd5ef27b8dedf7b61ed77b55ed27b35ec67ae1eb57ab1ea57a79e9a7a5de917a41e887a1de7b79d5e7479c5e677991e607955e4c7929e497921e3d78f1e3b78d1e3378bde2e78b5e2a78a1e257801dfa77e1df277c5def77b9de4))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x80e603880ba02a80a2020803e0077ff1fe87f79fdb7f59fd57f51fcf7f11fbf7ef9fba7ed5fb37ec1fad7e95fa47e8dfa17e5df967e55f8e7e35f867e11f837e09f7d7dddf767dd5f6e7db1f627d81f5a7d61f557d3df4c7d29f477d09f377cd9f357ccdf327cc5f307cb9f2d7ca5f23 else 0x867619c866e199864618d863218a860e17f85f6160857a15b85561538546150851e14484ee13184961218456107841610384020fc83ea0f583b20e9839a0e383760d8835a0d283220be82f60b182ae0a9828a0a0827a09b822208381ae06781960588146050813a04c812a04380fe03d) else (if page < 28 then 0x896e25a895e2568956251894224c891e24088ee22d889a222887621b885e2158852212884620d882a20987fa1fd87de1f687d61f487ce1f287c61ed87b21e9879e1e4878e1df877a1dd87421cc87121b786ce1b286c61af86ba1ac86ae1a986a21a7869a1a586921a3868a1a1867e19e else 0x8dc236f8dae3678d9a3658d8e3558d3a34b8d1a33c8cee3358cd23338cca32e8cae32a8ca231f8c6a3168c2a3098bde2f58bd22f08b822df8b722db8b662d18b422ce8b362c78b122bf8ace2b28aaa2a48a6a2968a4e2898a1e2858a1228389f227389b22698996264898a25f897a25d)) else (if page < 31 then (if page < 30 then 0x939a4da935a4cb93124ba92e24b792c64b092a64a8929e4a6929648c9222486921247d914243f90b6420905a414904a40c902e40790124028fe23f58fd23ed8f9a3dd8f663d68f463ce8f2e3ca8f223ba8ee63a38e8a3a18e8239f8e7a39d8e6a3988e4a3918e2a3848e0e37b8dda374 else 0x97525b6967659c9666598964a590963e58e9626582960657995de57695d657495c656b958e55e957655c956e55a9566558955e55695525539546545950e54194fe53e94f653c94ee53994de53594d253294c653094be52d94b252b94a6528949e5269492523948a521947650993ca4f0) else (if page < 32 then 0x9e3e75a9d627539d167389c7271b9c667159c227069c066f89bb66e69b926de9b4a6d19b126c29b066c09af66bc9ada6b09abe6a99a9a6a39a8a6a19a8269e9a6a6999a626979a5a6959a4a6919a4268e9a3668a9a2668599da67399b266199766569956651991261797b25eb978a5d7 else (if page < 33 then 0xa47291aa466917a452911a44290fa40e902a3f68eea3b68eca3aa8e9a39e8e3a38a8e0a37e8dda3728daa3668d7a35a8d4a3368cba32a8c9a3228c6a3168c3a30a8c1a3028bfa2fa8bda2f28bba2ea8b9a2e28b6a2d68b4a2ce8b0a2be89fa24688ea1f6879a16a83b9fae7ea9f32790 else 0x2a04a7ca9eca6e299fa66e999a662994a63298aa626988a61e986a616977a5d6971a57295ba562957a54694aa52693ca4ee93aa4e6937a4da935a4ce92fa4ba92da49e926a496924a48e922a48291d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2157 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 45, refAt (2112+i.val)<10757 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2157) : refAt i<10757 := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
    · by_cases he25_29 : i<1856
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5703, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2157) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5703, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45952157928726961 52708171526242318 10766441537013062 237635560473298082) (.w4 152181672456945890 140535356705015482 138137815666984366 48347336730939226)) (.seq (.w4 289150140325921794 40717586094165458 303646553586864578 144757768991870842) (.w4 148557509519019602 52708171550101094 10766441537013062 237635560473298082))) (.seq (.seq (.w4 130678797356695778 182188894312926382 159953048840020390 139409748773373858) (.w4 280986331973750394 48347285200773394 47500510845666306 237635577653692062)) (.seq (.w4 138137991718047410 152177291870540858 140534510396311226 68755157236254482) (.w4 159955149912477298 138419539885490830 48347336879443538 135885414442534110)))) (.seq (.seq (.seq (.w4 52708171559273722 10766441537013062 130675396022701798 71676698501550) (.w4 140109729620361502 237635569063495294 132363674377593258 303362944229642070)) (.seq (.w4 493889081249870 237635556187897858 135891135567045034 2185706836923450) (.w4 303082396806873314 45533458926707115 181200884421697966 109846883161802358))) (.seq (.seq (.w4 211108380478450 10063050517451706 224976148944330298 133209198995374438) (.w4 36099232342548906 128990136605544114 138137991889100594 136871217059796026)) (.seq (.w4 71637115700446 30893977027413138 84094671562412986 80580963244122166) (.seq (.w4 70019303560383038 87751947915823042 133773647790410170 24701596108919678) (.w4 274090353949347382 23715587713997366 128990128015605814 143764682367766066)))))) (.seq (.seq (.seq (.seq (.w4 129698363828932590 129271787681681426 138562068128140830 107738535337197806) (.w4 303083741137014550 298124390867476274 35960135546896894 80299488168711106)) (.seq (.w4 111677320936229054 177683645513929186 12182105903795822 48347671829348366) (.w4 129698363828801526 129271787681681426 196963281319300638 107738535342182090))) (.seq (.seq (.w4 303083741137014550 198200774135193394 84093649533078926 270435641762582278) (.w4 297879469017596862 148552836453703654 129271787713007382 303082246543180862)) (.seq (.w4 217060645398450006 43281800770293862 90995039001838242 126171229305376486) (.w4 182193769235946038 303223194420580146 138143094156891614 72697098782084962)))) (.seq (.seq (.seq (.w4 80299531212627926 69738631746489290 161077463583754170 131804010289106386) (.w4 127438201592157114 142359257375250998 143486256964771634 148552836453703654)) (.seq (.w4 129271787713007382 303082246642142750 352562274078550 146867203443334738) (.w4 136024876315383350 138137910042892854 136876456807305054 54507798377467442))) (.seq (.seq (.w4 250162794682189378 353516664988078 144609081437782022 140108346683101022) (.w4 303082332310930654 97043863897739094 302939958513174462 215235862795562)) (.seq (.w4 200060115786073126 25127828708598190 127864185153193886 303221450611560334) (.seq (.w4 236090506395328306 303083741137014550 82405525390923395 135323190482508174) (.w4 33425782958268834 148552836453703654 82966937791696902 110417650174730666))))))) (.seq (.seq (.seq (.seq (.seq (.w4 182188894312929846 71006157314040230 154181824788629558 82829829556339750) (.w4 107455196318468162 280984927503715294 73959717066675079 37370508414223026)) (.seq (.w4 74382290361585414 106189692761607082 129272749814649630 110411091564760626) (.w4 182188894312926198 175895766632047014 23438158412845133 236093323877613574))) (.seq (.seq (.w4 138138120581489066 303258280171607098 74663404468244797 105491992504504038) (.w4 143200409571885650 251153562179142954 136871427351318534 138137991712022954)) (.seq (.w4 297879469288526906 16396843165586311 288586341146758874 74663756641933746) (.w4 135321227602756646 148132586766142402 144330634506209458 110410748038942298)))) (.seq (.seq (.seq (.w4 138137991712016694 297879469288526906 106473165031902147 128427769632492514) (.w4 24704525223530230 37369825648250586 273808913219519442 82829434470860706)) (.seq (.w4 106751508876694006 144330655980391370 110410748020723290 107736134365284662) (.w4 303083741137014550 157668377488858930 166986290632003138 131808949403714238))) (.seq (.seq (.w4 135319526729909286 177686896645840486 69597894335465778 172198744520854510) (.w4 128990269749664310 41731197283403766 143626092332910022 144330827781185510)) (.seq (.w4 135884375091907134 280991644883160918 213259685232189714 69597932939055902) (.seq (.w4 236089410970519486 129272749753306050 138137991889100594 303083741290765470) (.w4 29379846216683314 37370701779639033 55665613110707154 243234931908872094)))))) (.seq (.seq (.seq (.seq (.w4 292809766964626694 303361750110244614 41730441293664026 280986331959329190) (.w4 182188894312931602 127301235195453862 122092220380712478 190635308365580582)) (.seq (.w4 230213878563276790 69737875961618025 107737324101240902 159386925815111926) (.w4 230180291850999446 302938021482924002 20619715169164178 82965644886344630))) (.seq (.seq (.w4 129271740433370654 71715003952992090 303083741137014550 246185948357402418) (.w4 10071086276347166 68750686376894838 36100654091669338 33289280278011679)) (.seq (.w4 170364823493054899 55381543903500658 274339544726966102 213293567195418598) (.seq (.w4 68337110956838062 106189718589212574 144331231438113758 129272943018184470) (.w4 193488111605980978 172196713035141961 106189718533380014 177686016178326494))))) (.seq (.seq (.seq (.w4 28079071487692806 131382381769070790 296857358091486570 193450487492973386) (.w4 9363761179987618 5137225453864734 280284130604285954 138557197840482526)) (.seq (.w4 297879469135040090 48774793391836950 29347805740860418 196229147927973718) (.w4 41589884175325382 138278810709197086 223176565989639530 70303334152606149))) (.seq (.seq (.w4 23297493914160858 37794825294119014 142359841454755582 71709635234041434) (.w4 297879469175934742 25130891012148914 6825920662378695 98023667199315702)) (.seq (.w4 160089204662539618 131806234872320298 251151388898826438 56367543888185422) (.seq (.w4 267895937305874346 111678613774470682 81559867782268830 177402114606961182) (.w4 161780296287327050 142219576463657970 127301067689758726 207849462))))))))
def a0 : List (Nat × Nat) := [(2157,2843674446191655089860405206559830931368419473),(2154,631398688374789124666461380619),(542,11115391885066975280818121390416017),(1635,631411988846570493182121058449),(208,5172418065444577162389109667651595),(1991,309514329593231469659382063115),(1132,10425468048490451975662184243216410),(1628,284380453795691259383710750406263507404881738185441291),(1234,42374030938927512361760605424827113568),(1374,5172418065443396354589012670144523),(1585,2127872530713763308240336731708243087797544318513003077656969419357834890444007623331017318825990)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 110417650120859441 36100654138986262 136449124666642098 278280009877229398) (.w4 138137789790362150 143205648371647850 106611918184716206 97322097124248494)) (.seq (.w4 213253337284545218 106647085338792734 212796362003177 303398849922408062) (.w4 251150302266596797 31745561681135022 286196539612661042 81704479356817058))) (.seq (.seq (.w4 106610784252399034 120262513884465266 142782522090524306 71709635253309406) (.w4 102106149506321474 177681502166912774 135886209004014766 280991644883160918)) (.seq (.w4 261672543707799826 775463019284006 237635556188160002 162490490734054938) (.w4 223144710247612810 48766641376269690 136872767288053426 303082396810682794)))) (.seq (.seq (.seq (.w4 237635251244794691 2181660861996182 198199472611462686 111255984683552142) (.w4 109850916209364742 129272805724719446 107738612649627774 132365774778863382)) (.seq (.w4 280985172480036694 30893134106042642 131805045424063478 105489832208832334) (.w4 69737558000732734 98310493669362106 22310974511582982 277749940975239870))) (.seq (.seq (.w4 144334650401168638 280986331967721050 127864185196192018 138562068272713394) (.w4 303082396808578110 134195972050978722 20478573766844834 38214456667215226)) (.seq (.w4 136454248494862026 182188894312926198 223183562719437222 11752987134335829) (.seq (.w4 303223138674737154 133214043570638630 138560273078485826 286754851045808327) (.w4 143202844948763422 274369861802856438 106189697095765110 124484432415230142)))))) (.seq (.seq (.seq (.seq (.w4 131804010216756046 127438201592157114 130678045841758406 280986340563292110) (.w4 182188825605251346 138562068272713394 303219814286296126 223183721500184358)) (.seq (.w4 264516115828121169 177963651624010238 138419535425374178 303083741285785394) (.w4 200060038485710302 38212322004107978 80294463094822699 142364759389047902))) (.seq (.seq (.w4 135291898412470290 127017977695116426 105484880048490718 138423306422521970) (.w4 173885395382375902 132369167759904894 69597993042382678 129271787708813794)) (.seq (.w4 170930767120861407 76915380417663146 86064425301382746 35679085814680682) (.w4 148130319023410110 79872912020676582 131803941449569102 127438201592157114)))) (.seq (.seq (.seq (.w4 144752911395131350 297879469126389338 38215788050190462 25123735591259850) (.w4 79907924806405914 500292845117009 272960721601232902 147145530363152606)) (.seq (.w4 25129611169566814 132370417595516830 133209198995379578 138559959546004290) (.w4 136450554924568410 303258280171605846 135321218997490593 107596376192913890))) (.seq (.seq (.w4 129271787708817582 135886153210203942 133217123288290362 294396890607980210) (.w4 51865949904641025 141096996600356582 294360503561553158 303223095686926170)) (.seq (.w4 55665892437200586 493901112117150 45251408457437262 252311352183037254) (.seq (.w4 69597091126779149 107596376192913890 143767723309077434 140108127515123686) (.w4 129271800562655406 135886578622471986 133212209711092794 55670925985255090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18234577060857758 89583352136400962 88177785394368054 69597391773176738) (.w4 177684362653405666 142364952514199930 129271787676307414 114499037337028602)) (.seq (.w4 135886209260261106 138143094156891194 66358349877708334 177966511856488882) (.w4 128003479566222290 176839345090924294 69597391772519390 177684362653405666))) (.seq (.seq (.w4 142641333551694202 71850432867274714 134618901845188402 303083741137014550) (.w4 41589953163592007 128850425686068838 88037047906012726 106189697156450762)) (.seq (.w4 109850525316221398 142642866944543062 71850432867274714 134618901845188402) (.w4 303083741137014550 45251408476280043 11475854360249698 294356655353696054)))) (.seq (.seq (.seq (.w4 136450554847496094 132367673267130162 6095880651476822 141090639900250682) (.w4 52151621064392714 31740270236075458 131802755979875434 177684925318632222)) (.seq (.w4 245661656248552998 107318732428478522 74383325521320110 69737549406735310) (.w4 204142434918795750 294361517229017606 71850432865832918 134618901845188402))) (.seq (.seq (.w4 182188825593979306 303082396806876874 52145122836127919 129975183136989098) (.w4 131802086092641414 136168774997576042 143767714592527958 158402296112158490)) (.seq (.w4 116749943635777358 106330645002783870 69596829118696370 88737690172983230) (.seq (.w4 296889019567117994 142641857591057190 144330655980654546 71850497277759498) (.w4 177971644585283350 201228673357778774 188377379436167493 204145123612495622)))))) (.seq (.seq (.seq (.seq (.w4 109850525316221398 55949291442473970 126173325187814338 142782535009116334) (.w4 280984588202610694 303223026904408338 133213592690036518 283207995069505958)) (.seq (.w4 88176166184884594 71850845182563234 44825991825657014 64950670851507482) (.w4 7536707689316374 107593876538065254 135891135567041466 45995223701851990))) (.seq (.seq (.w4 148132775779832605 70160852827180010 144329002368305086 204141129292880243) (.w4 142782535051319666 135891135567040090 138143094158201914 78886323771049243)) (.seq (.w4 88739116084038482 204148933244030566 296889986124684118 68755221874415702) (.seq (.w4 46093509612864794 10063058982469654 2181660861995618 133217015770842114) (.w4 280986615439757270 136450554922213650 303223026925244054 162455230060634534))))) (.seq (.seq (.seq (.w4 188524241654186046 172198826152368862 107314433100419046 120826971383336378) (.w4 70163060439452622 229193128007763910 88737690172852710 294357845027130434)) (.seq (.w4 136876461057969334 129271800562651150 135891135567040082 303082396810679354) (.w4 201751284017368726 142782530708373582 303087271733170006 267901263216025775))) (.seq (.seq (.w4 256216890525817834 50033764241711278 36099589044109318 234824972811572282) (.w4 48486162958983594 175009736134166062 131382433377225890 142498873958634111)) (.seq (.w4 120408305598435290 133211964873709362 159814773410038934 64668890946667090) (.seq (.w4 241298751096561842 54115340491886774 244538814163518626 201752620576998110) (.w4 175011437054201522 125751469253922930 117149034 0))))))))
def a1 : List (Nat × Nat) := [(1154,2596457948432968583120650862952454),(199,8985738876683144044421040489881745),(757,11155956704274278621666015892988049),(1374,2535524052937750554994303381389323),(1859,348740052109193595192804165542927004670387035736637468),(1792,1427419213796424214931178683829915360931602438),(1628,8742349956603620720875157580963985),(2154,6014206090307007160331),(2091,1059748006708737333308122439693),(1433,129363770350193166087594129),(893,6269735481931258172851975275328084998131024531049920139745600834738948171352546000028878108989942354198066965050321476498432368373514247)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 87471563901832693 89018589605857222 144330707469928918 128990132298387474) (.w4 234824508950257458 68754233887891882 127861389054643842 138137991738756278)) (.seq (.w4 230567029207405626 135323001338798274 176419838361931466 127862200858250742) (.w4 297879469139234774 138138008961224470 125785511113597350 55665664534060693))) (.seq (.seq (.w4 265789439606620874 25123340453348390 80294587747573123 82407230483143462) (.w4 82971125459130766 297879469129539382 135322211222097686 219378775766535882)) (.seq (.w4 180221283807593605 52004153416418734 36106593909278014 128990123835594842) (.w4 68754233895489606 25123022555252066 242990955405548931 265783170017592274)))) (.seq (.seq (.seq (.w4 55665514364475802 138138008961224542 303226084951138726 125785609897840482) (.w4 106894492695467949 69737549440425578 71004319949981762 160942537206599222)) (.seq (.w4 37373231304475290 138419264857899986 234824951190064934 107736645556576682) (.w4 132367497008193782 13303757902905738 303083741137014550 106581575453974322))) (.seq (.seq (.w4 209068062378493894 265786876465190706 13300115827920562 135891135567040090) (.w4 182188516505751334 106581575305208230 209068062378493894 131771850520467250)) (.seq (.w4 184860836416389998 41169797829957366 142500613253956286 131766176893702110) (.seq (.w4 184582724400382854 220607256515776066 92256277737833102 106610779945634182) (.w4 143767714617952378 297879469126389338 138137991714507950 96164523124397114)))))) (.seq (.seq (.seq (.seq (.w4 184585984265750714 36106593909277858 28080245120241330 144752911395524570) (.w4 148557509519019610 138137974601486102 74526892241166758 87474123661315746)) (.seq (.w4 40608123428345306 170364677545067510 263112816898281886 5137122395623142) (.w4 74275039543998 38218704437584266 138278712092069578 145737678670991198))) (.seq (.seq (.w4 234824972664901670 48486162958983594 135885882836847606 280991644883160918) (.w4 63794900767940882 252555379262820766 138282156670124034 146582537401470614)) (.seq (.w4 243405492574814546 209914351212469135 92115901166717326 74522787219179466) (.w4 129271740364820798 138137991889100594 199956693135856698 23012909477202309)))) (.seq (.seq (.seq (.w4 148132612571598822 129271787629120434 138137991889100594 136129576065766458) (.w4 85079834052330374 69737699745013290 248194625967948930 41169621741276738)) (.seq (.w4 23434065550317918 34411456443383814 142501060156658814 145597095794511710) (.w4 68754491739281938 125758006179333474 303083741137014550 286444085572083506))) (.seq (.seq (.w4 122655558014011494 37932882812407550 11053057652362830 133211999143007326) (.w4 143205649492677738 76071466561765714 214067711516114 69737549406472138)) (.seq (.w4 88596961274567430 90289328904931802 114216582971459578 68754100891356150) (.seq (.w4 142923276801609686 148557509519019610 138138008961224470 234824942600266150) (.w4 135004534999163306 68617666808316766 89864818452792878 88035428703997494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 229196396603181514 142641552651259062 280986331959332826 182188894312931602) (.w4 64073867358577062 302804301993803778 131382669531873994 166813947462353874)) (.seq (.w4 141794495066083934 250442448804453202 33285822647049130 64107899483389966) (.w4 146723304947781466 188490325376965138 111259961974788070 32587387979370018))) (.seq (.seq (.w4 33566168119054002 158681528917496554 258612649133409574 144752920085598638) (.w4 127864017642917722 37366518420278854 45811442017177650 114209522146541574)) (.seq (.w4 69598448347974510 158549840981729462 138563223575268190 280987817997831218) (.w4 182188894312931602 45849641441108390 55389468180552713 296889217094192762)))) (.seq (.seq (.seq (.w4 23437703231246746 34411456443383814 145878849962315794 109854700221303794) (.w4 303083741137014550 234824972694784862 55951180031561570 248160237300680230)) (.seq (.w4 175574056173633894 111679262261447094 287320837592258478 148552836453696862) (.w4 106893363095210846 109849408834308026 129272943016086514 138137940156813318))) (.seq (.seq (.w4 124526583382352294 199358691886436041 64528415584097002 492591968747862) (.w4 262553298615469350 138278677805469138 135891135567040350 145597379264582714)) (.seq (.w4 102387920938667782 136449468232963002 303226085096755030 211820386815842) (.seq (.w4 35959169383342474 182188903052807634 68755685553147946 138565311011557446) (.w4 124526742163099430 156997768536594705 140952883346080082 63825711601352710)))))) (.seq (.seq (.seq (.seq (.w4 138278480025426694 145597379264581202 20477788021523806 72325156897950) (.w4 111647441986460578 84099434751657918 63828490505750498 134201224646433214)) (.seq (.w4 64110300503677702 129691070840774630 124483075383958434 129271800562651566) (.w4 107597819337969502 135885397506465586 146583516613645370 68751661202479634))) (.seq (.seq (.w4 303082396810682794 182751479211528623 36101302632127334 111960548264969578) (.w4 163187611052482694 173745843257544474 71710687459870650 38211381411254014)) (.seq (.w4 45814182219025998 138278527370989514 297879469106466454 102392082740218930) (.seq (.w4 234824972593337274 138138008920596906 12603363603227046 135041685286486878) (.w4 183595646498311898 144616593508733726 114213005267243026 294919089882598346))))) (.seq (.seq (.seq (.w4 294636055847963094 297879469106465842 182189083285327638 12006696094998950) (.w4 133214103707780826 129698162076228438 148552639033708518 234824972624662166)) (.seq (.w4 114209595063345578 68332206059888830 131668911935262126 177684362678176818) (.w4 135891135567038370 68618585941151322 138143094202500374 72836484317749035))) (.seq (.seq (.w4 172200303665678306 143767714590166274 111965045090355142 84095955828018278) (.w4 144616335720650546 296889217173885054 106893363032033182 131668911935261702)) (.seq (.w4 107597973920744726 297879469070291898 303083741137014550 188491248800304730) (.seq (.w4 111259961974788070 144610335690003274 102952958236233746 294636055847964006) (.w4 144331716804807730 241191424188782387 0 0))))))))
def a2 : List (Nat × Nat) := [(1638,2555893129225665242272758776586271),(163,2672989526970308769814922876300619012367111209288372445216),(1763,21270183461563351763467965522245836807),(1420,29232352259621189703875829588010185070732644835360),(488,6014206090308349435969),(727,631417428127098828356533624878),(1126,316950433158231281103639273479),(1779,518611098565642688503472779926589721935882),(1729,1427417851835945595370745883445069092592156679),(325,6014215098059239039041),(2054,191585238100813924859921475136456080914689880515387399),(1994,6899816439584255483969),(1484,12857067688114408842770768790136227762943204280993220345462846),(1713,42374030983494260618139593718233178208)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129698114811662025 135325471055880218 88598009438215978 294642992232204218) (.w4 131662014187243414 109848734369121558 146580192379079666 144330303942760978)) (.seq (.w4 280986331959332706 136450554922213650 173714499865612118 40991892769933642) (.w4 71637971699634 183596135948950670 130115744450940558 123224757164772994))) (.seq (.seq (.w4 138558155501409758 69597391863747550 303223078452928694 280985679130987570) (.w4 144330239362408722 182188894319349718 71637004296614 138419535547401370)) (.seq (.w4 113227403654827602 130678664233294038 102387500089115927 41588973804523294) (.w4 114209870051737602 138415704311800078 138558155501409758 69597391863747550)))) (.seq (.seq (.seq (.w4 303223078452928694 280985679130987570 144330239362408722 182188894319349718) (.w4 131102288817267110 164031658161933130 69459553560104710 45817901512459422)) (.seq (.w4 143625418031833050 69737562360188902 142359377632239222 148552355425488862) (.w4 117870603655908978 297733642103361054 178951945022541230 294636055815722666))) (.seq (.seq (.w4 109854863295319494 142782535020252146 136447093176074598 297879469175934742) (.w4 274407133713469018 45815097020843953 41590047501129842 69876165210606846)) (.seq (.w4 105490605377916330 131804615768872258 187821378990444658 133214043546787446) (.seq (.w4 287743256270669730 142641432431629994 138560474794233818 130116341442613082) (.w4 123219268186081750 136308043760207802 107597973920752042 138137991889100594)))))) (.seq (.seq (.seq (.seq (.w4 144330239518118970 284079198150762483 7529818688126982 196117756758793470) (.w4 142359927543897382 182188825595678298 136308421558472306 287741946051764650)) (.seq (.w4 138562068221206950 101686955544248678 102390635237413894 120128206016940774) (.w4 142923276801740358 303223078464459834 96900164049112918 138562068211109426))) (.seq (.seq (.w4 84374269873790247 30892817267101402 102390442108325622 78046949680546766) (.w4 112240275217517114 143767727512554598 12604528837992442 142501047142782430)) (.seq (.w4 148552647489163230 294636055834069098 109854863295319494 297879469106466598) (.w4 144330239405526806 136023549266169374 279332945805910002 148129614664240049)))) (.seq (.seq (.seq (.w4 186658646383596594 144611435316451314 130395943799001371 81701859462550714) (.w4 113789981067911138 143629034389178302 172201106922344430 71708303844515814)) (.seq (.w4 144752919984934602 82263465099071614 108300759415982786 136308043760207802) (.w4 107597973920752042 138137991889100594 144330239518118970 279261667588115998))) (.seq (.seq (.w4 20450644720813118 281264487083476830 177966511889645646 89583343541093326) (.w4 88037868244766262 71849981948922314 108297881949114098 142782535153815322)) (.seq (.w4 123218933181647318 136308043760207802 107597973920752042 138137991889100594) (.seq (.w4 144330239518118970 56365366489423859 55809640661713478 264552034746699618) (.w4 228630272591861973 264525169703720042 288728388466967034 286758106577307618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144752851251434974 78747158192918370 117166409449409390 37370190571702214) (.w4 143205649494512606 69597950118269042 135323499644919990 129270598032889962)) (.seq (.w4 223564908373937546 297879469106465110 136448781143838486 136313038656048166) (.w4 219946759268016554 267334606564034833 215680967730075038 173749588588564250))) (.seq (.seq (.w4 178954427454261238 209914334171568102 105345482628599922 111678613721384902) (.w4 132366947213580498 82264302596071410 124063448481597370 144330707508464626)) (.seq (.w4 280986331959332882 182188825605251346 138143098454740774 48211189475549606) (.w4 20204774092513142 45249213611577174 278135814709904074 234829740188305158)))) (.seq (.seq (.seq (.w4 34129384341831746 97006667168026466 190635338292727182 142923049297709910) (.w4 109816244014616266 82970565947261990 58062414290456266 20203455314067458)) (.seq (.w4 262132056996781942 48624886011994250 109851427317809546 129271796299007538) (.w4 71715003951026014 133211402407583538 69176639667113750 25125427850577158))) (.seq (.seq (.w4 109885009826090778 494365979254045 35537162887955626 123783008587812638) (.w4 105208567685519182 130393706080307766 300266435858991810 135324912698728702)) (.seq (.w4 136308193930055686 297879469073047978 182188825590959170 177682459945013030) (.seq (.w4 303082332282490310 271104751433224022 269723398580670546 216244196721231010) (.w4 45249213611442570 163333858035598374 496856870880450 41589210135461890)))))) (.seq (.seq (.seq (.seq (.w4 290134414639563926 209912727814868982 92544040512065650 70019041579699130) (.w4 292244102621759734 300125741263161278 37372402498871414 25124994012356950)) (.seq (.w4 142500858110084358 129271800562651098 148557509519019602 136308421612605206) (.w4 133211818907476394 109884696139866534 130678213305242189 55521010257662543))) (.seq (.seq (.w4 248902496777475526 41728667445042710 37370027387716766 138139275823481522) (.w4 135010707020387386 184860995330184558 69878536023775118 76354474875359218)) (.seq (.w4 144330655980396518 280986331959332882 138137991750033682 133744048150352954) (.seq (.w4 69877088603414058 210198094008749822 270290716588576882 41306884596108962) (.w4 128989853139534990 110410748016137146 303223078452792310 182188825593973934))))) (.seq (.seq (.seq (.w4 138143094156888374 123188736518856498 99719260250113978 30752066896596734) (.w4 136167439337328346 270286790979814554 142923268212071958 124065518501563994)) (.seq (.w4 177963294941973570 123922843940098638 71709102639353638 303223078463934154) (.w4 182188894463794994 164879398626206118 107738612589332790 136308039468261170))) (.seq (.seq (.w4 136448347288838570 303083741137014550 70676094030415 262413085300168134) (.w4 17803376285648426 138419548358509234 13863783035900986 34273364593673574)) (.seq (.w4 37410236871151282 148132715650290461 69597902873758686 144329861387454398) (.seq (.w4 130678213390802591 130679789526880791 129271448497754646 107738711422209198) (.w4 136307609863786262 280991644842140074 153592082 0))))))))
def a3 : List (Nat × Nat) := [(2154,734156016883179585),(488,5172611204039826735612743373807761),(727,1940271013165781515690961522807534092600729614),(1292,42540427879315699877632074399882666129),(1094,46408163570236771370985051071079054352239545278588),(1879,234133045348952615226356243276979895386124),(881,1013399534812373057),(1354,347130055597914087993027748740234171858974),(1536,34155733419276483233701917),(780,72541563382941668405010462),(1959,10080988995280334247314192059326609),(1157,1228113899558690568630185599121),(1171,49268376075615623071522846)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 189365544129072569 135325466732728294 280986340531180110 110417813248745746) (.w4 136450554922208970 40711672084762454 55806526837031794 13862726481674974)) (.seq (.w4 169382998341651174 120128515408072370 128990132304024874 110410748182990626) (.w4 123640844995595446 172337003796432838 172198826152363950 144329509229367270))) (.seq (.seq (.w4 88737114663358042 176417162580528106 136449060249341682 297879469175934742) (.w4 124065518510088614 31457429374670123 73542576955788866 190919347292014910)) (.seq (.w4 132372371691864142 138419668584697806 69597297257811010 89018598207982038) (.w4 177683190185528926 55803202379124166 143205649492676378 129271787641442418)))) (.seq (.seq (.seq (.w4 107315042912766926 134620791436412874 135886209101925426 303087271733171258) (.w4 73717077091094358 184862713220370165 237219769103753258 131772713846902738)) (.seq (.w4 27515027499324674 32444868204629750 63264544135518518 278034074452296202) (.w4 47358386270183414 20619702103383326 126175425362723762 211121265508374))) (.seq (.seq (.w4 42299846828556290 41589201305928878 138278810839226966 303223078475730782) (.w4 129412508047313466 124065518445859618 136024485474012742 148130576783579054)) (.seq (.w4 106331117514329010 70160912940337086 126739925828962790 127018712227189230) (.seq (.w4 177964802517963362 82692364968724470 133213416552728518 134619571752341270) (.w4 161535668052495410 41729663877448629 99716623110701834 123783794477960850)))))) (.seq (.seq (.seq (.seq (.w4 289713928757385330 127020511728832162 34131089418818146 144613200472113886) (.w4 148552355431387146 118152843169433590 209912487258032066 89018598246126766)) (.seq (.w4 110417813248740194 136024893605481654 148130576783579054 106331117514329010) (.w4 70160912940337086 109849717961853414 182188825593974474 138143094310248242))) (.seq (.seq (.w4 190632851545461690 287177084992260963 102529994293056526 172339563691576902) (.w4 107316855457387294 78886577105209646 69737549406603210 88737690172852710)) (.seq (.w4 110411911962104726 144752911395000010 148557509519019610 136308421612605206) (.w4 109890043374150058 107739145162919705 293196757596966494 774462124786950)))) (.seq (.seq (.seq (.w4 10062732607815986 107317589934642475 89159327094737870 190637988400925146) (.w4 298015589450453910 134615474183933110 126317906788286750 299420490419077338)) (.seq (.w4 142782535166925490 297879469126651746 138138008961224470 124065518393827750) (.w4 246190436423107626 273671972728541086 11755465204371298 172197927545701662))) (.seq (.seq (.w4 89301142653963246 134624502395244134 142645370927912414 13303637706084314) (.w4 107738333515156530 136448480603873074 303083741137014550 107317589934639595)) (.seq (.w4 89159327094737870 18653701269719514 164600500838011546 494039390953030) (.seq (.w4 277745796205314054 204145188093763134 140108127515773914 129271611582648278) (.w4 13303577576410970 109846754385662906 297879469106597506 138137991738756270))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196087620165637178 127297399824908522 139826953350840639 147426992443301518) (.w4 138562068211109838 113226356855180271 160934071826058970 493902064983662)) (.seq (.w4 107460586663249194 142782530757531102 177681485051793250 130678110194830790) (.w4 123928449056836598 136448480608849698 303083741137014550 69599058371056095))) (.seq (.seq (.w4 160939547866893274 129271740431536794 280985683463179954 135886209084236050) (.w4 51871013840686934 109846754353283074 22307461170107035 272683906897091738)) (.seq (.w4 211121309418702 272405884840771930 160936597262632306 167551834687083486) (.w4 130677483094738370 280986619730530146 127302618179117330 37510326825845114)))) (.seq (.seq (.seq (.w4 138139228685536306 25832537225273766 114492650541060763 180640674505099258) (.w4 71010710911124170 295061257620496502 89302087511770374 142782535050137266)) (.seq (.w4 135891135567040090 303223078464459834 177681485205278550 176452978282401222) (.w4 134617531555711433 283378839099610126 299423046165006306 69173856536174786))) (.seq (.seq (.w4 129271740431535898 303223078614802226 37510326825845114 176419005195553842) (.w4 303083741137014550 301820685739139391 178949844783532470 113228495707507962)) (.seq (.w4 299422994468506138 138560414662987310 136308421720350514 37510326825853354) (.seq (.w4 176419005195160626 303083741137014550 8233214168179007 184718316573753350) (.w4 196962855851721022 13303912583991246 109846754385662906 299424437626408558)))))) (.seq (.seq (.seq (.seq (.w4 184762387220205398 30755296739659481 128987160099227562 31039622611701378) (.w4 133775610635814826 99716623194850002 132363610167510174 138560401926332142)) (.seq (.w4 177681485043142490 149256072838057414 287319961330454682 129271787681681426) (.w4 130683895646585802 80299990740700610 88596372889733102 88737114637800426))) (.seq (.seq (.w4 280988032771364522 127301415594565906 176417802585050162 182188894312927014) (.w4 70304685916791206 171495636922863170 27941671308201554 146866739565368790)) (.seq (.w4 20619934138434470 33285724038693318 211129865797794 41589201306189826) (.seq (.w4 151648799148024194 124065518393823070 149537547814768198 90292236488606666) (.w4 149256094430596730 303223078452794262 69598250746711846 184722061792709078))))) (.seq (.seq (.seq (.w4 303083741137014550 142782535163256626 137012143346745578 110131313168946630) (.w4 241717918558752983 70383787507874 25408594897994322 137575076159229658)) (.seq (.w4 110131527964360938 130678539809263226 280986624029691862 303223078464463122) (.w4 124065518393822754 149256072905425962 177963595681436566 184722061772267838))) (.seq (.seq (.w4 236198328179302822 69173856382689474 299424437634141978 13308942031327062) (.w4 299457977027202098 210475621925980869 184757039883162530 226665574110791281)) (.seq (.w4 184723414552876510 25827032313302706 138560208436142410 135891135567040350) (.seq (.w4 303223078464459834 124065518483734906 303082396962459398 29767059066757451) (.w4 172073014 0 0 0))))))))
def a4 : List (Nat × Nat) := [(780,734156013661855774),(1354,10515153082103819149343),(1845,155350546835641406918483982),(758,8742307865735996499622709486182542),(79,5801172743509229198157428853686276),(763,58489338087488358229064848536190058527),(1190,792320314938127971141781028895),(2013,204058636039337983098114342374324616373440994264134119068501671968),(2144,2599351908007540961181598222387292877752438553388425519136),(2127,734156013661855803),(2130,8855171311394246631469),(1312,12037467989460761033609156286452267086849516985672026723110524780831563790)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101685663744724733 96901495374678954 143624730841254078 239047011413987310) (.w4 148552363978334330 177681485041569558 299423136198888902 303223078616632770)) (.seq (.w4 138562068128141094 138139305894284338 298543133003813946 10066465014749222) (.w4 196962856074674178 138138073382716478 13308942031327070 130678544117074994))) (.seq (.seq (.w4 117308468713201994 71851884708956642 280991546043207218 136450554922213650) (.w4 109849494741651234 303082396962459398 175431407481561419 71851884526766554)) (.seq (.w4 226665770708471346 113227022507773598 209915145893645946 144329509204988018) (.w4 58057218388069978 138562068334444546 134198591939871806 136313395141091658)))) (.seq (.seq (.seq (.w4 280986542419419562 303083741137019154 124065518483734906 25128558980270931) (.w4 169907444879525806 296889513510636690 101966438578587566 196970041315493490)) (.seq (.w4 134198591939871806 13308830318534986 136308043651288114 280986624023798186) (.w4 182188894312931602 67069699549405606 12455274162619874 138564589492044114))) (.seq (.seq (.w4 127301071993245526 250134234251724686 279579528239062126 138419535371247206) (.w4 38359828241909186 272928961509265250 196125324327846230 56935884158076390)) (.seq (.w4 138419535436910694 303220089322411066 249324746789457442 46233882215253874) (.seq (.w4 11892697870827542 299458204623900506 299880288157113917 289992272777513201) (.w4 173883333765567358 185146069487257942 66506355400052486 24277223204523750)))))) (.seq (.seq (.seq (.seq (.w4 252702185724775990 147994606827805950 256077845337149506 280986619730529882) (.w4 138137991750033682 177682249546272410 303223147240295878 290028131632485434)) (.seq (.w4 148096222375908073 70020119639037146 98451600716662722 127161519913897106) (.w4 9081663376266706 24281093190127538 261424727382229002 46376968942854558))) (.seq (.seq (.w4 246228772359052334 142501051574067530 138137789882634202 131528273428025182) (.w4 72325220339250 177685298889695294 303223147240295878 141092684580459578)) (.seq (.w4 271561519225479218 46233882042375086 11892697870827542 138419539731488818) (.w4 127864022100022330 138562068374946882 121955013598219314 208224681056996714)))) (.seq (.seq (.seq (.w4 24703524582263954 23715587745579698 287315954125701134 144612045045834058) (.w4 148552364021321734 130675928435592858 280987955463130102 131664148935155986)) (.seq (.w4 67628518598315810 138143094315229234 87472075005796111 133774438063740702) (.w4 168818712652745454 296188905707212550 146582588988005406 67069021965193130))) (.seq (.seq (.w4 46233882215252642 12455274162356246 142782530601943386 303220089169055578) (.w4 182188894312926198 196971205513257382 87470996062310242 135322662115674046)) (.seq (.w4 133778874789599006 24277970528833254 43285142271364662 246221655364797090) (.seq (.w4 136172056507129442 289991649960988450 142500591941127218 127864228105228250) (.w4 107738535495533634 303083741137014550 222966719500066610 143772198553322482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 209918882504314654 80580503717744754 74524067140406198 87751952210921414) (.w4 98448521033353658 134197277639249042 128001486564039862 164600062677418618)) (.seq (.w4 3730864193471654 46515155093618698 144330651685428054 148552643188166234) (.w4 107743800878763570 135885397353105398 280991644883160918 66359745471422738))) (.seq (.seq (.w4 248055361837007038 1338326891434778 131523407097040738 73790547980652614) (.w4 52284164035513854 31745222124175562 214699060849739650 38353239870873130)) (.seq (.w4 133210221114499498 147428079013923890 297879469091000402 138143094157413522) (.w4 177682666243135447 270149626956414982 143204773246735810 86769182147414766)))) (.seq (.seq (.seq (.w4 105345697376969042 142782530725546422 138419264859738118 182188894312927358) (.w4 146446610263253414 127723499214280134 113232399941831194 353877528583679)) (.seq (.w4 18930813778859150 132368759864631546 217377501179088510 116889036170527422) (.w4 69737579475569794 142358746273226238 127864232405700614 71709038396900418))) (.seq (.seq (.w4 138137991713984202 297879469288526906 196122184843464342 271873871529185350) (.w4 116184219156160101 65907156968347862 144928442415781006 106895673811473513)) (.seq (.w4 69600110486817846 144893262480082830 255516935255689058 74352379364510) (.seq (.w4 17944100908503202 196125985918223026 146582584646766682 138560461897138282) (.w4 107743800878763610 135885397353105398 280991644883160918 218076858157474066)))))) (.seq (.seq (.seq (.seq (.w4 41169827848323918 183877456375124766 96901001385025686 161781872540322082) (.w4 177687961855921206 66507652585424722 252694162489673154 144330277943581594)) (.seq (.w4 131523407097171546 182188825590958070 233417219966050098 128987078518972814) (.w4 147150293416223146 219405393170522 255229464522065122 147287766810822474))) (.seq (.seq (.w4 144612242630578242 182188902904958818 67344058679108006 69737698801590698) (.w4 82966916381086014 170364677545070154 280986340480452326 67348448139747602)) (.seq (.w4 303228168002277154 138141096996281907 69737698682839462 71005063094538558) (.seq (.w4 222580527665842486 49752182003145206 302382385854877446 66644223931515514) (.w4 53271108594632082 492591964816590 225539339178018086 302240879571307034))))) (.seq (.seq (.seq (.w4 129267496997947258 127863944637255514 135885333086929986 133217123288290362) (.w4 3768943606172722 177963294909341929 69597645350046446 136313313532907270)) (.seq (.w4 153200459281275934 146582584647555338 67068927477616554 775467132066830) (.w4 3730258575818758 138278527365615566 303220089162633054 280987955463130102))) (.seq (.seq (.w4 303081533519241490 128713475084357462 253263456344153910 67068983132882758) (.w4 20619659334583506 23995748207624214 138419539624657574 146441847262088858)) (.seq (.w4 138139275829517566 303220089322411066 293481891849377222 296749123873082050) (.seq (.w4 65515304553875198 182188894312926810 65698476319383974 189230484565724833) (.w4 135323207668141822 16994569385746230 0 0))))))))
def a5 : List (Nat × Nat) := [(1256,631425892231428881358804770961),(491,911158024647463669006088921119),(2154,89618654011457),(1986,21103725738325885682032185292987031566),(881,2576106203608278081447067971215374),(2127,710616272862004394886208929823),(2130,708140089223596943904897875972),(1210,940873120095352194017647927325),(780,72843794617162345679683615),(1525,740496472143817885461366271994084572069920),(1919,90060328760797165253456500405742084128),(1589,5531063968849943237200652094055658938968940576),(1029,2341936068855420816393543873146422519142423271456264003616),(1602,34563234232685421780144766584512315422),(1932,517271072620870694059757828288391189995585),(696,5760607943042600432172509264297996),(26,596736365983463334816556253198),(2105,412464269032522163166656986670452791410694),(466,4259770396361225132123618981911162627765575742),(120,518810984588780133849102349658883385833244293374251038592438373738963670961143812)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 35401935820358113 234122848649286906 5278285260587214 66216994714222594) (.w4 129271740360623982 133217286364270426 145598916868116294 177964248412524386)) (.seq (.w4 66965109466795862 41448098734873069 215218679252130 128708562946558694) (.w4 66922675081381630 131523119338423850 147145543293800138 38351659457253442))) (.seq (.seq (.w4 138139275829518762 296326683992200250 196121888455986998 296358080049909802) (.w4 69739404880843961 288301786529464894 181907208928698342 66503885705120074)) (.seq (.w4 215124237812294 252702185726083074 144752911538396058 280986619730529882) (.w4 131523329797333266 137578761202241226 146441847144386358 138139275829517566)))) (.seq (.seq (.seq (.w4 303220089322411066 138556171238053318 181908458762969319 177684319700978742) (.w4 131668976358328250 212375457304598 248620485038374914 147150087250708050)) (.seq (.w4 144331725317151998 38355189805944410 133210221114499498 280986611138366514) (.w4 257764938500743442 303083741011841066 116889310131883670 270145611110483394))) (.seq (.seq (.w4 147705731577093018 135885333086932606 303081533519238202 90986900173950806) (.w4 296326237310754610 163048342408304855 68049983841830158 270150284034903710)) (.seq (.w4 130684011567451738 182188894312926198 137017035473887654 138560500612140874) (.seq (.w4 292383216784016655 67625331877548854 271700075796827934 138419539672239354) (.w4 135884233393250730 280991644883160918 208259753817350418 195978436562457529)))))) (.seq (.seq (.seq (.seq (.w4 128708803363799310 300125341903031986 87471563908386186 24703511766697918) (.w4 237918113623383294 59181984351717218 41589287208683066 252694162489671966)) (.seq (.w4 142782530725551002 138278527371382790 182188825605246814 130684011480682138) (.w4 138143094135131850 145598916868509494 127723280037908322 113232399941831194))) (.seq (.seq (.w4 196224638138392806 41447488849511294 5140854791278434 290096413852762398) (.w4 105487268170895350 187675577533139522 142359897252110482 129271787676307410)) (.seq (.w4 303082396806876718 65657042773377303 71384565619014 71006102301115546) (.w4 214698931896916002 270147737120081990 45673620909920342 296325558533953750)))) (.seq (.seq (.seq (.w4 71709038396900418 138137991713984202 182192545185996594 196121884186321318) (.w4 296358080049909802 128709705287010373 199919507288559934 98025677245056994)) (.seq (.w4 134193205893859174 233414539766599222 302241270522256638 296326941470693642) (.w4 196125556383354690 138560414533619754 131523119334362714 135885333086929986))) (.seq (.seq (.w4 133217123288290362 3768943606172722 175572832185682361 36103295644405426) (.w4 143767272134607862 40990896335294450 86627903600662066 155306092650236342)) (.seq (.w4 138278939686143970 135891135567040082 136306312649708602 127728524471766870) (.seq (.w4 111960251911545063 177683632558639158 64105928142560798 142499350633583338) (.w4 38355189805944794 182188894312925174 67351978738000294 256185692920947114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 167696287508139934 138419535357085530 240704109579407002 9219562039090578) (.w4 10063999635359518 138563876273848466 38354902043266906 256249682491017082)) (.seq (.w4 69878776541938317 87471022668187582 126175429908175746 36108208940063858) (.w4 38354902043134490 133217123288288246 143626994306190386 148552836453703654))) (.seq (.seq (.w4 129271787713007382 136306158040188794 303219032760454998 35960135755014375) (.w4 48352370469444074 138278797946455930 303228168043302482 196083982049546126)) (.seq (.w4 254669590023835462 182188902904958818 24286470284059046 82967204136394983) (.w4 92257553351247810 41033887960073210 24281599889313362 216387403959539515)))) (.seq (.seq (.seq (.w4 112099537696656778 163190372811738214 106189697104153654 67626487181545246) (.w4 144611787503372174 107743800965533706 143350222449870838 144757275082952686)) (.seq (.w4 182188894312927358 68085705053774246 296329166201095325 303087271733170006) (.w4 195950812572484674 111678880009358730 161781559094871994 144757275082821646))) (.seq (.seq (.w4 135290296358604926 9784259779166438 87477508111404722 280986813008252882) (.w4 182188825605251346 115238067931647718 271694002595892897 228493413470506674)) (.seq (.w4 38354901952562322 51440821223492598 139544735199987782 10064222966845646) (.seq (.w4 177682550353362946 113232563011393338 297879469131237914 129698363758551270) (.w4 182188825605246994 48347603010392070 303081533519233130 127156618262843222)))))) (.seq (.seq (.seq (.seq (.w4 134196650555285622 287317057862050022 133208146675437158 129271800562650162) (.w4 135886578622471986 109890043415170902 155309867975247941 128704736019417058)) (.seq (.w4 135891135567040090 127447045087498070 63824453176295531 177682984145061218) (.w4 136309237612744314 273948937893644702 69737562307764562 71006802441078862))) (.seq (.seq (.w4 129271800561209298 135886578622471986 303228168043302742 163189637272014382) (.w4 69737562324405358 178218004790839374 41587929959826070 134757053501086334)) (.seq (.w4 75509646256967422 172201063874889858 148132612571598822 142501051404979122) (.seq (.w4 303220089159225310 78745981370306086 69597950118267170 271697803659383286) (.w4 129267806274134354 13444452475146246 135884233395211954 303087271733171258))))) (.seq (.seq (.seq (.w4 125049417028833110 129695181341270414 163190308483567390 133771736513449062) (.w4 82270221140827690 131804014512375738 132364030864987066 129271800562651454)) (.seq (.w4 127447049248510078 109848386361165814 182188894312926198 155348093332169126) (.w4 177685238893840269 144330312263862138 135891135567040090 303228168043302742))) (.seq (.seq (.w4 68085576239710623 81701245260732117 298437883547163058 302941603424048058) (.w4 82550136865096262 261138957342149490 302799925457127362 143204352316608626)) (.seq (.w4 138560461907890138 131523119334493786 127447049248509490 280986542359121442) (.seq (.w4 155309249408868626 182188894288675230 55528727101677990 183874570187381018) (.w4 106473714749476614 298473252604808162 0 0))))))))
def a6 : List (Nat × Nat) := [(294,5753804610212997405694169625128483998522359820),(69,71333006664885131148795965),(256,35394752305501301334592500606110801981),(1486,2832539046016493707526025394637313899406549137),(780,8892064772602825400352),(26,4219177004745431955053210191241249),(2132,992896828580560204787828908177),(1103,596739390991606335957161746479),(103,72843794986492701509689377),(483,42041723991981112605248059385262104721),(732,72845861039859848163369007),(2120,168701113197950154480833630562836263738625722935506213322427334087364641520390383757784503812960977076528824700723206)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127441083625709857 287324673037371382 135886578479860594 13866682140135430) (.w4 146446481291805254 302800934774447358 14571069706928818 303083741137013810)) (.seq (.w4 216498550296872002 41310707127491262 138278798030082494 17944770767294302) (.w4 128705513555401407 298435976594660030 302802691476623446 177963294942891874))) (.seq (.seq (.w4 143766696590512446 144751653104586738 182188894312927358 15836912501858726) (.w4 51863201164231238 298478282215063554 190209530974636269 34129921236475958)) (.seq (.w4 102707565275319882 130540916071275609 183880647461117246 190211970529300230) (.w4 80434741016862250 71709038243285066 131804628819451698 128986648997986706)))) (.seq (.seq (.seq (.w4 132366741201164818 144751653104583050 129271787669885054 51870871982640678) (.w4 15833592396449082 138139276085362690 14571069823456314 138565310828579890)) (.seq (.w4 133771453134310355 153761347533213430 106470042464487998 240879377609724166) (.w4 142923268357162350 130683848497893218 14148139950346230 47077314788917698))) (.seq (.seq (.w4 41310372040213954 287316005654956902 135886578479860594 24281105954574342) (.w4 182188894331016130 109846054226174374 303228043319641246 15415790028295762)) (.seq (.w4 184860836416392922 142499080015122706 131805040992784350 56930008616440403) (.seq (.w4 248472579250002198 190210798004672998 69878441523486250 146582571768287826) (.w4 298437810684107282 138559190502936130 131523119334494042 127441083624916034)))))) (.seq (.seq (.seq (.seq (.w4 24286307301263350 287316027151160258 135886578479860594 130115753046381626) (.w4 14148139829497522 15837183232642098 47077959036764658 298996796208645570)) (.seq (.w4 267760236953182634 55952396583507334 64115033550947326 138565181943906886) (.w4 177971807661264730 138137197056299326 54509701199762490 62840622189707778))) (.seq (.seq (.w4 212723338779474 145597409488998802 132334340946202454 130399628985961318) (.w4 20486549599754042 196118237863411714 172197928499090822 161779866824674270)) (.seq (.w4 287324690121034806 155309249408863090 144330707454067102 138419264853970962) (.w4 303220089162633342 182188894312926198 127446886265725350 122092581144202290)))) (.seq (.seq (.seq (.w4 143627621511138406 135323207757269078 129271310833746926 182188894312927358) (.w4 195950696491458982 121953554295525350 144330707485396330 109708266415558674)) (.seq (.w4 155305946660413442 125054185703804538 129271787825467170 297879469106597530) (.w4 173881559975267878 135886578356784818 109846015701226554 296604258875412014))) (.seq (.seq (.w4 133214043570766514 138560273078485406 98592736572187050 256638626220412442) (.w4 55944846112791706 143626994304618106 148552836453703654 144331854272204566)) (.seq (.w4 98168526905118298 15411298413781046 126175240832614974 92121480341161934) (.seq (.w4 69738631747930306 292531667891063926 280985683431460322 173881559975272722) (.w4 296604258875412014 287319965625423326 135886578479861350 257623917496308794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234821240484726142 12600044753592738 14570395243713466 38354317917491030) (.w4 243379230183989674 257628899650897786 302944610119779710 38360056004149938)) (.seq (.w4 13305115164484010 14570395243056818 24321650454105138 69737875832381397) (.w4 142364737781045394 173889741900025862 232821745187098750 302270111056470414))) (.seq (.seq (.w4 129698819168079649 204566021817699914 111677870843302626 105484875743692870) (.w4 143203742466514538 134195971909294226 132367630196998834 13300077061149626)) (.seq (.w4 109849498767789770 129271787676306422 135886578622471986 303228168043302742) (.w4 98448881878207539 144194514132341250 136308387161116670 62984091375832582)))) (.seq (.seq (.seq (.w4 154889382095554278 18930534573219410 114915490126300706 97181419804363746) (.w4 261141693247986774 177685784250353598 253823279424935366 129694116254523198)) (.seq (.w4 144330707519868902 138278527365615626 135891135567040350 38354867677107258) (.w4 25130895241709130 138143094135131930 172197043785468899 69597928644086970))) (.seq (.seq (.w4 133211887563903478 255228013059841098 196123112562953202 144617010169322542) (.w4 129271611584221190 297879469135171418 127864021987430166 303220991036032066)) (.seq (.w4 303081533521855178 183846933124681558 106893620817105202 109991284279413706) (.seq (.w4 144471436420384758 23722548702841842 66781697014173558 246087785580135642) (.w4 153901273207473634 49477604490675826 182188902905353694 67907566891503258)))))) (.seq (.seq (.seq (.seq (.w4 109849760770630058 281407874417762726 153904245550777727 265080831042717234) (.w4 298998174887772162 49473292487693242 67906604882796350 38354317925484106)) (.seq (.w4 138419539723226674 138137991889100594 303222932590761018 277888011199218755) (.w4 138278797984990574 229478030429555763 272540270184696278 109848893241758198))) (.seq (.seq (.w4 136308352941099506 139683655904200290 129271787676307322 182188825744318258) (.w4 136024854852865778 57535702000935334 135039546377311641 3732663861187026)) (.seq (.w4 138558791195628598 134624661239041882 352301173900354 161779866808288742) (.seq (.w4 182188825601315770 133217123288288858 19879628846604710 241056355927268034) (.w4 236793317419720501 241017078637857614 92121596052181954 111677320936229154))))) (.seq (.seq (.seq (.w4 109988900659728886 177685028400992118 57496037902976622 66639683970341538) (.w4 58336966694077006 633320876344778 53130031843442698 144333928841940786)) (.seq (.w4 71850424271834714 182188825502617330 143626994453126962 133217286362040202) (.w4 41908862926397862 260861631213405809 172197927357353822 161779866824674270))) (.seq (.seq (.w4 129409501540191286 134617600313069574 182188894312924226 15032817441907110) (.w4 106189697152128105 144329650975999930 150099122368908274 88596372860636286)) (.seq (.w4 133773128101601502 131098398639197858 48907748488578494 17522274813154234) (.seq (.w4 351863048308170 53130031843446398 142645078981674150 71850712034512850) (.w4 297879469041979122 1191 0 0))))))))
def a7 : List (Nat × Nat) := [(1711,17678427440192959166168707172998332909317586627358106954604555),(729,344401150076263035956091841648331669872685),(1377,318525565662069350504984581293066760331271),(1392,84416241265503681913428997502832181461),(1103,10993699907255444145480880205922467),(1572,19915268213465245857508470933900541527964120219664),(2147,2576175541246910292998735410880553),(1100,345766766195628991603168324005199684558993),(272,89615365578799),(1712,148111481378564298789126798216473400030641011469734824774226509831),(408,316951037621258196303397503024),(106,589325351171364710639913771073),(754,39549096956566495411496896710529130638),(297,3642908103907535474517564865987628258398288856206271481816104460823839819216147841054)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148552836371914725 129271787713007382 67907592756072138 303223134454222618) (.w4 156429720508466343 67910062360566706 9927892191187719 131801093992554538)) (.seq (.w4 109989630777559034 133216607796005194 281128899149070743 182756435583109090) (.w4 139541655761650046 41589699754919526 128990248155808326 38355073779961982))) (.seq (.seq (.w4 107595882303131638 70026059552459830 69597198470679662 92116631190442486) (.w4 177686059167188926 136024468322456326 297879469130326442 303083741137014550)) (.seq (.w4 71010285755859351 13440625682226998 143626994295840874 71002623534203063) (.w4 290100915063037750 13445148371783242 211417793629726 288586070316745890)))) (.seq (.seq (.seq (.w4 148552759141667914 133212415876337430 35684514743484599 95071980998037282) (.w4 219625006069913606 223992554032273814 140671116084186786 54544064100503442)) (.seq (.w4 71981555320666 92116132951425430 70019041568557346 111960092992931774) (.w4 300127674082987110 177684362653534538 62840622190367494 144471444914636322))) (.seq (.seq (.w4 71850501581246298 297879469041979122 144757275082952682 144331854270107774) (.w4 303223069810691674 140108385450397386 84937992792474791 86064425207928694)) (.seq (.w4 69737566586342322 142639718703106122 71950589333458 132372736796726362) (.seq (.w4 129411404111352762 70305696273991742 71850432855607614 182188825502617330) (.w4 136024855094566706 138143094157418922 71951487374427 299139024045277586)))))) (.seq (.seq (.seq (.seq (.w4 280986344824050618 182188894312931602 140289345088463270 14144119775495601) (.w4 299138912376784218 140711557553525690 142364716248014857 151506459578568650)) (.seq (.w4 75789540590160342 161782740123715554 140249200068338002 26110899511954966) (.w4 144327572180370142 134617600331026010 280987955463128130 303082246486434066))) (.seq (.seq (.w4 35545068850089814 48203021546229322 132367484048311662 175575280371174914) (.w4 97042185601094670 69737549422856762 89584756507609558 131528273428024878)) (.seq (.w4 143626994211426034 135886578479865830 67909783193326650 138137974714208026) (.w4 35822287645942182 45248595052265874 177684955518410926 120828070978587798)))) (.seq (.seq (.seq (.w4 69597357404261538 144610477344491454 297879469126651910 38355073835536150) (.w4 177964257105872778 128854424131408986 136028342454650022 156397994733412774)) (.seq (.w4 177682459893767134 138143094159509386 78184559378669994 82263241809797130) (.w4 69596816213215338 163190054916918382 149538140631009610 55805873811033726))) (.seq (.seq (.w4 126880440112972510 142782522133778382 280983566005372922 148552836600504594) (.w4 129271787713007382 135323027220270874 138143098366788654 118154388348707238)) (.seq (.w4 88034011303184994 83255065622679706 38073611791961762 142782534924832334) (.seq (.w4 71855741434925182 182188825502617330 303082246637166386 75510929245310806) (.w4 33996681631600382 128708472787899658 26107729835399806 38071563055599606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 84937992792474567 133773725083834230 299137533685466054 93523666707481658) (.w4 105344374493088894 69596820517751354 88737690172721086 142782530723711430)) (.seq (.w4 71850501590683226 182188825502617330 83255477995898762 133217123288288930) (.w4 150062385395868070 112521973513783966 88596372853164414 133773725083830730))) (.seq (.seq (.w4 134619764988907478 77092981617004534 34414411426500385 30334828100394474) (.w4 71637978776294 102254914369163006 177682116403202894 38355073779960778)) (.seq (.w4 135886578479865830 67909783193326650 131803198600318746 303082246637166386) (.w4 269447351400370006 101826255158181994 303220991018995442 182188894312927382)))) (.seq (.seq (.seq (.w4 292386290742174118 138142067567693542 67915087620939570 122092284781371818) (.w4 3738122714685454 238624339377326530 148552836512944354 280983566005372922)) (.seq (.w4 149537646627332370 303083741137014550 30329725739402298 66221663572363715) (.w4 230704042799334686 133773725083835042 3729545627634114 149538140755133498))) (.seq (.seq (.w4 131803198349577854 297879469135040090 38355073882722070 133217286362040202) (.w4 34024565691326886 85219141291413673 74944853670562958 280986744288643122)) (.seq (.w4 128706600096538667 151504101673864934 75789647900909014 69600110461389286) (.seq (.w4 74388921678497738 129271787612735570 134617600331026002 133217123288286274) (.w4 149534618640518678 58055483279085334 38073474185756674 303082332322333862)))))) (.seq (.seq (.seq (.seq (.w4 74982117009067862 132364017999479953 128994130917525474 82692008300677227) (.w4 89018593901217906 135322202632030686 142217519122024554 38355073779961982)) (.seq (.w4 126878911216295730 149534618640518718 41593487770718358 38073474185756674) (.w4 303082332322333862 74982117009067862 273383999328159225 48628781561614538))) (.seq (.seq (.w4 177685174309029126 83675444104728242 89863173503650102 280986331967852250) (.w4 133209203232284946 51863033653429090 3729545642968574 67907115919675006)) (.seq (.w4 303223134454222618 127442435414003546 71637976811970 67910058058383466) (.seq (.w4 41873618578378522 290097436298642490 292384260247587386 36101856687098330) (.w4 41169810714463818 71638120858762 106191857373487414 142638606265157714))))) (.seq (.seq (.seq (.w4 134617600312807386 143772434914935874 148552836600500210 129271787713007382) (.w4 133217286362040202 74978934284558758 136166120665975149 51164650508191778)) (.seq (.w4 132371723184180846 134197277681453026 273808689892098790 85499607143224094) (.w4 69594690224982990 88594680842487742 106189121631619546 142782530723709354))) (.seq (.seq (.w4 297879469073174098 144757275082952694 144331854270107774 303223069810691674) (.w4 135040740402332838 38355073837107282 231267336356307366 94510864995648498)) (.seq (.w4 48626363490963230 180640416808373938 26108185046879962 161786652939584222) (.seq (.w4 88596377140791866 142923268224387546 280986331959332870 143768904316690706) (.w4 303223069810692082 303079351677160282 252561210791137110 1163))))))))
def a8 : List (Nat × Nat) := [(1217,39879416019374838272727008959508496432),(101,85740074033843674613868640657727684638),(45,309829034568566916422423720868853351800114143093178398),(1111,4868332951281786671533945403080729),(297,72543592691430660055244830),(536,683359773162275596896137603253428638253110),(547,2676413408031735783712433965506617746741592088),(26,155351690758980350451023934),(241,72543592691422962668257304),(2058,39881059050551012693254189727946702864),(532,72543592691422962668462110),(106,6490965356326521299810720072319006),(671,263426904286103790246705060546127344700092316152758297),(290,2832368885888978420084390261174891173240176702)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138415755879974025 72140540679226 303082332322332778 14324259527921494) (.w4 14146241591710649 128005502423468502 70675882639766 138275039844696170)) (.seq (.w4 144757275226611506 144331854270107774 303223069810691674 135040740402332838) (.w4 38355073837107282 3694817685741990 41587930005707834 67910062360560042))) (.seq (.seq (.w4 303223134454222618 14152472378836134 175154249005695383 88597206071186506) (.w4 111958795912939462 107598790012898406 142365158567252922 71850432867274698)) (.seq (.w4 138137991647399666 297879469288526906 211181486009191958 96899940598748018) (.w4 69596816213215702 163190054916918382 142219576442685770 181448692073304070)))) (.seq (.seq (.seq (.w4 14144914333831962 6969389909610846 52143254468362278 55243937668335054) (.w4 248620287461756706 138557463936834734 280986619730529882 134620967573594386)) (.seq (.w4 126878996901463106 138143098362859270 35545069091529126 127017067295870538) (.w4 175575280323202738 92115647621043214 88596377140791734 134195929056610778))) (.seq (.seq (.w4 494207091154390 138275018477602090 131528273428025182 136024854950907894) (.w4 10071983959510790 301107858537776578 74946833665556906 41870440056033010)) (.seq (.w4 148552836600499914 303083741137014550 160054987579002886 88596428785783666) (.seq (.w4 69603623736117190 161780627038997614 177684362629026334 14989691539621030) (.w4 126877132948179802 142219576466539462 38355073779961426 144757275226611506)))))) (.seq (.seq (.seq (.seq (.w4 144331854270107774 303082332322336346 271518838000258902 52848947937090478) (.w4 229614481414620446 89866317425607550 88035922620123634 138419539735810006)) (.seq (.w4 134617600315166290 182188894312924226 38500793625158054 215786715031740842) (.w4 71448957224094 272544440744874946 131241386620946774 172479296098344922))) (.seq (.seq (.w4 128990321289137734 143626994211426034 144330827781185510 274936105998552666) (.w4 131523067701821806 182188825744318258 120826095218788546 33989063445645246)) (.seq (.w4 138143094159509386 218643197004587434 71384553169174 25826370681509074) (.w4 187571824072004250 298019592467191945 221067634063115458 134764999268044577)))) (.seq (.seq (.seq (.w4 70676034689634 71006102299154570 134195929061723650 92118190255183058) (.w4 88737690154895290 134624498171839358 287319965625418818 182188825605246994)) (.seq (.w4 136024854937538566 303220093463765414 284044396903727470 139690300340373054) (.w4 196124495658553206 182188907294557134 138143094159509386 10063123689309254))) (.seq (.seq (.w4 223035506395382942 132366174107277457 177686639010319962 303079351677159922) (.w4 278915608108142422 134201705631652033 67907008787453138 136023957180980870)) (.seq (.w4 131520220221214550 273427004884066730 88180796153337469 88878689675446470) (.seq (.w4 136304556058281922 36100250360815670 134194451684462154 165303058491838006) (.w4 273386700835852030 142782535018415262 134617600312807390 143772434914935874))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148552836600500210 67909783193325334 38492096310743994 33991988364381978) (.w4 303083741290761882 273246314395829118 42863660022570230 12878440109769038)) (.seq (.w4 38356525689409374 138143094159509386 31499266558198854 241724597226639437) (.w4 138134203490443542 66641207837298526 43137957936168970 138138120597478342))) (.seq (.seq (.w4 268845104734474078 52988985130687546 12455274162356246 251154378070229338) (.w4 138562042565428426 303083741137276758 38495587926347418 26110885625307562)) (.seq (.w4 92114969175595230 111678613721384902 241756203770383954 146585908867440077) (.w4 77054571734310126 241720035837939866 298011633778624114 274936105998551390)))) (.seq (.seq (.seq (.w4 38355073779961498 297879469175934742 136024854950776810 131809911387655714) (.w4 294043175355097510 35963524472052762 158967148630576930 107598034076766278)) (.seq (.w4 138137991889100594 41588462814696506 58058910553015954 158998965878327178) (.w4 248339057078638921 66498469739699214 131523407097172478 163611484732360242))) (.seq (.seq (.w4 57915372736286498 107597823623502934 182188825744318258 303082332322337046) (.w4 136133432946528086 137860265319702026 136305355003465542 493893573743146)) (.seq (.w4 254249984377290758 251152999530169918 158968978174443586 111397688574806158) (.seq (.w4 71850712034512738 143486243838168818 107597699063284806 280989772120134586) (.w4 55807974094610706 153898313993880050 25834582683485810 77093175039299354)))))) (.seq (.seq (.seq (.seq (.w4 136309452476849237 139263900296613338 130535787882284534 230459868541946314) (.w4 119846765547165918 74804691732860198 70160844212996290 112100834776385478)) (.seq (.w4 153898795115154542 142641788861613854 131523407102939098 143764514858928122) (.w4 67910221279203306 127441818225017926 280987817997831858 177964257003905298))) (.seq (.seq (.w4 241717042136424182 148552836600497022 127301003279273750 303082332428764102) (.w4 271553096553828182 52848947891739706 38492662990439710 138137995969889222)) (.seq (.w4 131528432209039194 271553096556192170 52850940653277018 158406443971872602) (.seq (.w4 73820834995701710 278875222280967390 141518242793590450 261002626520915494) (.w4 144611654118870090 143350385519431518 148552836600500206 106753351403900934))))) (.seq (.seq (.seq (.w4 129270872782212086 74382470637620386 110974213314907234 33994333370779590) (.w4 297879469175934742 138143094068547314 219517318377312214 247772387679213917)) (.seq (.w4 136309091491448802 287324836113223694 129271787681681426 88737114670303750) (.w4 182188825498556074 38355073990467378 142782535014490534 196405498054607243))) (.seq (.seq (.w4 127162125472959118 113510215493815602 59747219200609426 190492273050717950) (.w4 142358510197610302 144757275082952682 71426725753589886 119136553865643966)) (.seq (.w4 70019423832573882 291397985407797730 136872153212456578 131521195182199454) (.seq (.w4 48211761782654810 219484178375578554 141520561869492154 129975294839561766) (.w4 142782535075957722 8358902 0 0))))))))
def a9 : List (Nat × Nat) := [(101,106390194929467234798018585),(1332,174243348770867445656765414377240972746768),(1584,85740073910023677230601312961751629849),(1981,539794149184474322119988617244),(2117,699641816613527857224199853897196033531920),(306,21270224078383597683898625746163712006),(1851,403602608724920686835631644678),(1129,386160888127979141257465521638630001851743655485054983),(1618,174245675832687353340190001338395398610955),(1922,34348923901679111628504664896543415860829241221161),(241,1080983768275722305),(1929,155351690758980350719402046),(1559,155355011335053099487731743),(98,188590438178988496291098339806319727332952898326216745),(63,7801476318471290393556169886736436457314907039689162751192567319240731936576793591824)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 297879469073170685 38355073744702642 303083741137014550 8976234970418778) (.w4 6123672086315205 14145545685899994 36106727091372935 138278995514954134)) (.seq (.w4 144757275231587922 90287043841822846 204142434901232802 280987955463128006) (.w4 303079351677165842 247807889998810966 160092803664778301 164455382450113186))) (.seq (.seq (.w4 30477227624303770 136171510964227646 8940852760609670 65939952188067466) (.w4 141516662145753294 162348980110172250 138419539735420154 143772597984497234)) (.seq (.w4 144757275082952682 90287086791495806 71427563237215854 95915306355984954) (.w4 88596372891962614 42858922581366442 106191857421977254 33991593303150282)))) (.seq (.seq (.seq (.w4 135883215511029754 280991644883160918 172581173798445330 135324358661835018) (.w4 59887733372814394 131523716410445514 71849775702286762 120826095253392562)) (.seq (.w4 118151975562708926 33994333370648514 297879469175934742 138143094068547314) (.w4 172586044303937494 135324358661835018 38492852004392650 134722123713023566))) (.seq (.seq (.w4 229617131438150790 291965501021946610 131803129611618354 102251207756682026) (.w4 142923268211674058 143626994298195538 130679162561699814 74381912312711686)) (.seq (.w4 118150283345463226 120825846089976418 106752092959345350 107738904713172650) (.seq (.w4 114358299848673274 129268553558328262 182188825605251498 219480115276350202) (.w4 81033824713248510 92962125549736521 172623271944194398 144471393468485590)))))) (.seq (.seq (.seq (.seq (.w4 278837092744237074 136309091515962090 164317419420061306 113790672492763358) (.w4 64108195918710718 135323065955319810 110974887588727622 106753351402719174)) (.seq (.w4 118151593334474746 88877856418499170 204142430606134370 33991391368253398) (.w4 129271787678146534 135886578627448474 134624498171843642 303082396809364546))) (.seq (.seq (.w4 26530114078803623 125330626895220510 73821827187019234 280985150844637130) (.w4 125365940110561010 130399268217755493 132368609510884302 291963744339823702)) (.seq (.w4 135320922684981614 133211410748869446 138419548318533886 143626994298195538) (.w4 130679162561699814 70441924098984454 88596372884883522 89018598234327154)))) (.seq (.seq (.seq (.w4 69879017084224570 69738386972543454 142643674397608410 280984588182556634) (.w4 134616444952977682 148557672586478658 138143094202502934 219480115276350202)) (.seq (.w4 162904744557316351 41169540137290838 12878410316847366 143626994295836322) (.w4 291999212363123206 127727781171896049 209773042599006614 291962494634627646))) (.seq (.seq (.w4 144611834574737010 144330711949840026 92116652614946434 111536729477418146) (.w4 110974213314907382 118150283345856454 120825846089976418 106752092959345350)) (.seq (.w4 107738904713172650 114358299848673274 129268553558328262 182188825605251498) (.seq (.w4 41588746128925094 291997575923302402 146582563260406869 158401522773073458) (.w4 131523407103069986 38072963165261442 88877856434752798 88737114654707050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 64110459566230490 106191857564712962 83252613246422194 271700123040157402) (.w4 69596880641794154 142782535075957206 182188825498553334 134619812378255154)) (.seq (.w4 13902042767754306 160089668341400725 30329351900304322 271700110158403402) (.w4 287319518947510590 74381942426112018 118150283345463226 120825846089976418))) (.seq (.seq (.w4 106752092959345350 107738904713172650 114358299848673274 129268553558328262) (.w4 182188825605251498 71638035669414 271737815627143262 36101813715930913)) (.seq (.w4 229614468654632522 271697743520007010 81003334557045690 142503404961334430) (.w4 144330711949839954 118150283344415238 120825846089976418 106752092959345350)))) (.seq (.seq (.seq (.w4 107738904713172650 114358299848673274 129268553558328262 182188825605251498) (.w4 222266377689047462 113229045455196614 163892964968697630 131661975774627714)) (.seq (.w4 111538022300325982 69596824858986478 88596965585913790 114351964700346842) (.w4 143482906734562294 142641789075132394 129271800562651098 71855741434925182))) (.seq (.seq (.w4 138137991647399666 297879469288526906 127445095125910471 280986331907823690) (.w4 136165158638360651 73821990326962126 218781311251977158 41589699584788078)) (.seq (.w4 3734772564169658 88176020176048278 129691788229021646 109145334637725770) (.seq (.w4 303220991081383870 136028213533541086 105484880056358570 144327331676360818) (.w4 280987955463130714 142638614952091922 57952876622974938 136164484253943489)))))) (.seq (.seq (.seq (.seq (.w4 158966946716261534 111819892414419670 67909052979416094 69878875430391578) (.w4 144330664575568822 142638614952087130 107597780827312090 33991451642240818)) (.seq (.w4 303083741137014550 239187399924090574 41591898624952662 204143878008540754) (.w4 148129425637050846 129271787574988774 297879469175934742 142782534921555698))) (.seq (.seq (.w4 130156245992284582 138276195306111081 107600476947451742 270571860902613946) (.w4 127438180117315962 252553429538768070 111820158727429134 89864968738374130)) (.seq (.w4 72140561516142 67909795979664442 136028213505630634 105484880056358570) (.w4 144327331676360818 280987955463130714 142638614952091922 260614859854647258)))) (.seq (.seq (.seq (.w4 171353314570604145 89864968923973182 177963342203782766 67907013041782786) (.w4 69878875430391578 144330664575568822 280987955463130714 142638614952091922)) (.seq (.w4 129693811312103386 238586995869549510 26142785391239278 254242274868533441) (.w4 204143878008538182 148129425637050846 135885990068948966 134624498171843642))) (.seq (.seq (.w4 303082538550363202 303219956016942934 84937679259867331 98448525314820470) (.w4 131805835635527430 109283456548935902 149393228544807866 299562434884604058)) (.seq (.w4 142498474457762290 74663911256559258 113085395914656874 69738756325705674) (.seq (.w4 254242274900118450 136024854941205574 105484880056358570 129271787676700786) (.w4 297879469175934742 101682930 0 0))))))))
def a10 : List (Nat × Nat) := [(225,25257928367953478425576533435485437960),(270,46225587369326640447105634003588386120074218971199),(241,119857706803265),(1806,155351690758981999718408254),(185,39829488080897858750987117528290398402649444843549),(775,23112436844148284496274575227716049573077813043246)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142782534921554973 33992061378830758 62144784924385706 87613126133883054) (.w4 38499461923669790 129693746668572362 109147263138341290 182188825549674154)) (.seq (.w4 38355073990467378 113931354200805206 143204914952865730 129276632400856006) (.w4 109710178814171583 273528731133479922 201752620577004362 109146082058377662))) (.seq (.seq (.w4 38499461923669150 131523716326166218 67909314989067878 69878875430391578) (.w4 33992473704991670 182188825587290118 38355073990467378 138143094165802966)) (.seq (.w4 25834341064221098 62423233195480002 131523342706869202 190773795182807482) (.w4 128852929447790366 127299577288657170 71847662556220478 88881953873135498)))) (.seq (.seq (.seq (.w4 143204914952865730 182188825587290118 38355073990467378 138143094165802966) (.w4 113971434734423654 281269761054022145 25827032318673866 41591404806738882)) (.seq (.w4 135323027332988930 231448621504597758 128990132255262898 82544991614994426) (.w4 88881953873135498 143204914952865730 297879469126651910 142782534921555698))) (.seq (.seq (.w4 38495068290621866 303083741137014550 101828577613022150 142923276795185338) (.w4 13441360036661435 193307022837354146 88175156887490302 73102653981854)) (.seq (.w4 34278724784164582 129691788220367918 204143878008539210 148129425637050846) (.seq (.w4 129271787574988774 297879469175934742 142782534921555698 132364782590304682) (.w4 83009183098276150 55665699002978653 83670977382387254 189083923183767330)))))) (.seq (.seq (.seq (.seq (.w4 110270354135648442 82548766897144902 105484880056355530 71847525173366898) (.w4 182188825502617330 142646535008100774 138137789882634202 303113449524863251)) (.seq (.w4 87471821656885665 97606204933343166 142782530715847150 127865568132533850) (.w4 138142935245458210 80295343728657475 83956137441691582 2607683213003482))) (.seq (.seq (.w4 38358428364770818 135748104439270178 182188825605251346 38390365586263682) (.w4 220190378393797745 188524306113170970 120826739493247018 69737557996538090)) (.seq (.w4 88737698762787906 272685169467395786 129693579228684262 54684028460801218) (.w4 40322697059960286 71850961013900210 280989561714051410 132365521365434890)))) (.seq (.seq (.seq (.w4 126175403888148546 35121466132601594 144330651685556238 129271611584483338) (.w4 135886578471472986 48485763517060154 297877691016742810 171105817014112006)) (.seq (.w4 80293952093626293 88596377140791734 130540305264380378 58062789063935994) (.w4 274930685661872890 128848256801902282 142643695918190374 130680317899640794))) (.seq (.seq (.w4 68470486863512838 134195924805947170 138142935245460222 162485903741460407) (.w4 35258591329584918 69598727576689394 89447390568454222 38355095347203814)) (.seq (.w4 136305956176856986 130678900603555418 138142935326459142 58336515919610947) (.seq (.w4 64389175843065474 146443281723759614 45251047562743882 252170610548480186) (.w4 83527714617757385 44409147986087462 129269099025731366 222718456280715098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141688636908970258 121250571303325445 217935086829244158 19355427009796594) (.w4 127438210181956538 251994770274844682 246087205932828134 52004278131429306)) (.seq (.w4 146585771376313086 138423014458462002 127861389172480314 126173522787240646) (.w4 87470996981617678 290134706801414106 99294702661603318 92115901107078210))) (.seq (.seq (.w4 132365091792029630 89447386308745402 130678703142801170 138137940154582970) (.w4 106753128092304127 114498410078476694 136167525202466698 67767203252211494)) (.seq (.w4 285488187734691486 131384005341419706 104360534880619270 69600200693189758) (.w4 135745402853329366 209913951887761682 105346530620542950 129271787625973694)))) (.seq (.seq (.seq (.w4 38773180431245235 26255910447808634 133774871862517818 103797073916399306) (.w4 173608769460182730 239046788069133970 138560075290838950 182188825674321498)) (.seq (.w4 89439844320874134 104361063403294482 38781705868581515 135038421254602778) (.w4 182193141996916442 297877690931941138 290274988926242646 4860890698846050))) (.seq (.seq (.w4 217236549000822806 277327376324822322 127440353629114018 103797073916399306) (.w4 101265860699951906 138560406072659926 45251090553048854 89439844320876730)) (.seq (.w4 280986611289231122 220888688543044367 83107907211959942 222721436994571814) (.seq (.w4 136454085385196602 121251506533273430 142923276762552010 131801845473512823) (.w4 251005312642261302 217232395797726834 101123697293594794 135324930032997214)))))) (.seq (.seq (.seq (.seq (.w4 277329004095933814 107882579986157350 172201029622898482 148130057053605862) (.w4 93523666737105314 85501320668058638 106330859779065810 80293144526261170)) (.seq (.w4 69596820508314038 88596961274562494 142641857659603418 144330651685425098) (.w4 148555353304141842 45251090553048854 38353995798616250 297875036724988398))) (.seq (.seq (.w4 149399128765992790 280986434985074242 274934572607275370 136448927097229002) (.w4 89447386381750606 129271740431535846 135746867480434874 38354867683270930)) (.seq (.w4 133773128287685103 205973297929327478 58062788971530234 274930685661872498) (.w4 128848256801902282 135886402384236878 45251090509796410 67767830146780722)))) (.seq (.seq (.seq (.w4 138142935326461734 159525945252286615 39759124413489462 73257983834657898) (.w4 131809460558829310 135886578471473098 67766803639768122 143767560142788794)) (.seq (.w4 172618649593810922 13026960334849130 281127876959735318 128570140277935902) (.w4 191197717028212190 169804386229622174 142219576460905226 135748104516079634))) (.seq (.seq (.w4 182188825605251346 138138008827268758 120826095199521002 69597052468399498) (.w4 118151975550912982 70020287121262530 89159340014242274 130678230619854670)) (.seq (.w4 143486282540453422 105346530620412702 69738670448250886 276165069053299162) (.seq (.w4 81559713234354562 280987117887099026 214991097500274 251571440976732122) (.w4 146583392083972662 243831703810671622 252135365927575606 161710158))))))))
def a11 : List (Nat × Nat) := [(558,8965451508669984839553770819485754),(2116,10939375681),(2153,4612194978516762468381),(272,9298059829293295214669),(192,87067030152148955412406015204945920016),(1791,49268450024745146948100125),(635,7379485849036392079404),(1061,8722065063562960278341927031414861),(682,5152227268542431597436754235105357),(1233,7853695162471263606153893482268035001645916532672835959181343152807095623930638430578178489550329833000714111921729622423973858032521490531042657256283404623992894107282677789)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124907572534907717 96058221472452274 215684588347002862 74382286027036494) (.w4 113789946678283158 78886173369633714 69737549406603246 149395551948573154)) (.seq (.w4 144612113771595654 144752911395524570 135746867480432218 297877690931940994) (.w4 127720441183407958 174272755220809266 174168223237343894 154743134180938926))) (.seq (.seq (.w4 148552759141271546 118151391430118582 70020673668319170 69597872867314146) (.w4 154779143238519254 256916514790381889 172339039652085846 107876077258611670)) (.seq (.w4 143205649438154546 160093413502550094 108019297351306930 99433215317052366) (.w4 69596829152774878 88596969916794814 204846908372748762 144330638806944574)))) (.seq (.seq (.seq (.w4 135888979352162146 45251090509796410 127864223958636730 89440376923292738) (.w4 225250356603555991 250729820807175002 129271611494957446 222718456275996506)) (.seq (.w4 2605346617762066 212692382752562 129276074150140162 45251090512154454) (.w4 205978198528270239 242427515732430538 130678904861822934 128008397266683142))) (.seq (.seq (.w4 280989192551994426 138142935245457918 92083788635245038 103937437713894798) (.w4 142500819479366926 138142935245459422 117586650602704143 266064842422685470)) (.seq (.w4 4855449791431242 284783778905129086 138564735449891334 127726067510349658) (.seq (.w4 89724231275185714 114492981433139274 132372685337595670 149396750245764054) (.w4 135745097997027822 138137789783941394 106752681405352439 193727856536389562)))))) (.seq (.seq (.seq (.seq (.w4 133210229804174402 129270877093822838 45251090509928762 250727875183450298) (.w4 128009836083874302 138139404739219606 287321421625986231 69882019231238130)) (.seq (.w4 179090577879402786 34555165910702222 213573268452220250 13159382634532514) (.w4 67773783160201294 132366642299211558 90010198707870678 142923263923392054))) (.seq (.seq (.w4 135745252580986886 130680317899640958 138142935326459142 89440376923292738) (.w4 25974744853942423 114526512102837850 51306908433188289 48624886024576742)) (.seq (.w4 83952460990320330 251011235495747378 182191613029451654 297877690931941138) (.w4 127440525209440086 137719532139286678 44830875293778438 10484945030421874)))) (.seq (.seq (.seq (.w4 135319329283834142 2746509269604290 88739051717330278 205408913396141746) (.w4 138278810836994386 135746867480434874 127440525193191698 138142527224221846)) (.seq (.w4 281264121942546127 138839003412893446 132372298741915910 2612321749505478) (.w4 124207102240031458 149396733247033126 138557227747706418 45251245171871322))) (.seq (.seq (.w4 38390365736736954 133215001434987341 147145319767934478 246080046236895546) (.w4 206538249321648206 55810039849753558 135745531753729998 45255497137589890)) (.seq (.w4 52848234972387514 4292495601370642 274227144237450890 178948487519475174) (.seq (.w4 127443355669562434 96901525433911051 124205238161837398 133210569029752771) (.w4 142363810174540082 297877690931941138 138562076800257574 138135015366001358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145881571999847482 56373238926344834 213995480874294098 52848861885172486) (.w4 275071423264916118 197244361132015738 135745531739443042 178956806949504262)) (.seq (.w4 127443355669562434 147709003289955994 249597942080672170 2182000408992002) (.w4 240450001185211842 142356203583511766 297877690935086938 63441651454906198))) (.seq (.seq (.w4 198094854659314889 146863496983941218 23434103932524802 10063857894622834) (.w4 258894226954190854 48626183187533654 224097167506866238 10063857887811958)) (.seq (.w4 242286116828382235 78295126966874 17948125107520538 2181661091368786) (.w4 135745252578760134 132365091751530114 138562068369971386 135324654924534750)))) (.seq (.seq (.seq (.w4 97889452788780886 53974598660329250 265221516940084674 135326093839506734) (.w4 132367673107482378 280984957527198042 135745527444479602 297877690931940994)) (.seq (.w4 182188894222095326 25269776422637094 222718456283338214 274902498981650706) (.w4 297877691013858414 127443355576636382 262866659641462566 280983166721661301))) (.seq (.seq (.w4 67766829612206406 135745196866998054 178956806949504262 274267740396258370) (.w4 45249170585755805 214029522765389103 138845149416982029 145881280958107526)) (.seq (.w4 18793748263670030 235109484099339842 262831423673667334 23293667133949402) (.seq (.w4 70375187353378 4292628690837130 142361988891613558 138278527365615630) (.w4 222718456280715102 138135015366009106 143344758172259386 105345645861738318)))))) (.seq (.seq (.seq (.seq (.w4 93382169004541882 135041212904966738 142923272494187594 213995480771006470) (.w4 129276473479073570 118825646597803806 119138804541362154 93240714256518066)) (.seq (.w4 117729788871379550 144330655980523070 133771483256622355 128425855168483062) (.w4 132363691692428603 103937403349439426 178956806868505282 274232556024169538))) (.seq (.seq (.w4 131801574993465615 130963266042401786 27377596976666514 142923268251389686) (.w4 143766988768221006 105344632216686706 69737562291374650 153618157650643870)) (.seq (.w4 144329887174298938 52987670929935962 29626862649279054 43422525286580238) (.seq (.w4 56372873886367762 147708218164974558 57213931628074042 297877690953961246) (.w4 196970770439442262 56369871783530186 182188894222095326 287176973218783103))))) (.seq (.seq (.seq (.w4 99296180192611226 134201963407021766 251288299684040294 101403106514900070) (.w4 283660292644867138 144330651685425102 148555353304141842 274233792888246038)) (.seq (.w4 52147253338775346 53128412638282398 246081128329970990 182185849221219906) (.w4 124204757055115366 283695807940071186 49611392766772653 176281918461120162))) (.seq (.seq (.w4 135039722530212930 39055832231907018 227224834889682510 222718456280715030) (.w4 275079996148097298 353374925295258 53409896201651686 38356426680245074)) (.seq (.w4 138419827535318870 63967033381651759 57352087756145630 55663156324539130) (.seq (.w4 227224894798499478 297877690931940994 353624033396522 52846929080026598) (.w4 38356426680245074 138419827535318870 36523223152362799 264212146))))))))
def a12 : List (Nat × Nat) := [(2023,18777536180887306878425849891471327243),(835,42540427931301624671248707302556540980),(813,314470925711910376503368744977),(272,900816143681200205),(450,27086225232929021054549707341638656029),(1839,64181608348603478153984386571981358374369827062374901235601989638),(262,25913028517066330999686333885734073514315517758767156831657996),(1629,82212969881311905438760977),(1948,900809546477215821),(1520,631425892120806973608247451772),(1954,7379431778350656651281),(1867,631409872340721752016261996591),(836,42540468496122041269366584143512887416),(331,5172509674214786723615199751176224),(2015,4148210859906417434632619645235206282883432509)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 213571086611056409 129972584596180890 57358934113060270 55663156324539722) (.w4 138419539723226914 45251090509797690 38356426905163962 213957918114778966)) (.seq (.w4 46658607054261910 52145019746322066 52846937614911274 147705714392499686) (.w4 297875036728921690 182188894222095326 131384974850494106 60589324862265283))) (.seq (.seq (.w4 36529102846368570 163327803063600246 246081059740783174 177829004317629922) (.w4 64248473811754306 40322598274270686 132364318641029950 70375187218446)) (.seq (.w4 58196744638240694 242281345116866162 136305956176856986 129271512759080898) (.w4 135748241872326490 297877690931940994 182188894222095326 132333408856116890)))) (.seq (.seq (.seq (.w4 287319677761558214 49613922645905850 64248263560206594 211125602813322) (.w4 58196744686600194 242281345116866162 136305956176856986 144752911395393490)) (.seq (.w4 135886578471472730 222718456275997754 280990764373844242 163327386514693770) (.w4 46800594447407847 101402539573317374 51162142369712118 246224202324837746))) (.seq (.seq (.w4 138280189639594566 45251245128751418 38356426905163962 280990764414865238) (.w4 131383429735980682 42855276024634086 292386226239145246 117587007125652438)) (.seq (.w4 48628923371162378 167269599644028178 137434355853102794 248902625672762846) (.seq (.w4 3590908466371886 138419264853967510 38356426835166470 275079996148094010) (.w4 131383429808981394 297875036825652682 58618066920247126 232428462409319074)))))) (.seq (.seq (.seq (.seq (.w4 117590292567491410 107457137640279314 99438700132241502 132371500082598266) (.w4 48626273445414506 130678982158651266 50181283549873414 297875036715684386)) (.seq (.w4 3588808154613246 242283595800448798 182188894222095326 57779273909175091) (.w4 55802957705184214 99437295547388866 138419264857903058 222718456275996434))) (.seq (.seq (.w4 182185849221226770 58055861085609586 165689744161443614 246083675475084834) (.w4 44266164316737614 634643746063842 212517358600870 117552339118523034)) (.seq (.w4 283805406757979098 287322117393417450 212517358603878 144752911397094042) (.w4 297877691018579546 38356426754297982 275079996148094010 136165291697439006)))) (.seq (.seq (.seq (.w4 154183902655909718 55248154115674186 138421305067377110 178952421857892538) (.w4 254915679691542358 178951940693758206 99298962207117142 133208601819290550)) (.seq (.w4 196125401761910394 283805630168763202 214132095111729066 225255252839695594) (.w4 144612113889297202 138419539723226978 178954513271688834 163327386561872962))) (.seq (.seq (.w4 135748701420588694 58055513302835474 242808652089720834 153900706323045454) (.w4 58055513238344118 45251326609915906 38356426905163962 163327386561875798)) (.seq (.w4 159527629074497639 135007305166161830 57776331856615886 246083563627285314) (.seq (.w4 154183903713627974 136171541067013754 52848586936750518 52283979071947414) (.w4 131382235691681218 138557588593777382 130678900562792026 178956806949504262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 50213658934576194 99296558203609409 48628807410716338 273811657834829462) (.w4 144613754458801378 129271611582648274 297877690931941138 128009140434443890)) (.seq (.w4 141090081672987282 138135015366001174 43704046528992314 144612500328094550) (.w4 38356426649309018 155059213739822934 104784400937585833 213994329789502350))) (.seq (.seq (.w4 297875036720401194 138137940327468674 54678105655774379 70379521508638) (.w4 130680451105490438 23160407340156166 182188894222095326 183844038268489642)) (.seq (.w4 172195944216858010 143204768959368578 209916275404638226 107175241743274098) (.w4 105345254995331466 69737562291374518 103515611796147102 142782530717813510)))) (.seq (.seq (.seq (.w4 182188825587290118 136166429939928806 206853139298062098 54676533602226485) (.w4 72161932936478 141091018039301302 23160407340156166 182188894222095326)) (.seq (.w4 64676600457499831 33004004024190618 186549239700856094 206817748535281562) (.w4 124344480908513030 135745531747831582 274236086566061318 128004759562297138))) (.seq (.seq (.w4 50173677079954106 138139404691641310 214978903879617707 132365796178466502) (.w4 242705765190930122 142504758102269254 129271800562651098 274231142989631250)) (.seq (.w4 128004759562297138 178949247622516454 114069836868158530 222718554990382742) (.seq (.w4 105455610973856018 168396925351824710 132367720420411362 142500634740196318) (.w4 135745252580593626 168431804824625426 71702382449253 168394352644529130)))))) (.seq (.seq (.seq (.seq (.w4 45251515830699766 24567086493277810 50173677079954066 68896560420819934) (.w4 48485763520335018 263711084593617082 87471821656885665 97607523502983102)) (.seq (.w4 142500716557307654 297875036720402394 275079996148092546 50173664195448374) (.w4 138139404691641310 78887320302951751 104499150684358018 192741517211932638))) (.seq (.seq (.w4 213294621199170 146585900459429578 126172642456575718 86767313836641914) (.w4 142782530723455298 45251249508781918 131527577643327090 114069836720049718)) (.seq (.w4 24562787061799098 182185849221219730 263675844308832006 138137790025633554) (.seq (.w4 205126824283906371 105488629617987274 87611214722567066 213995480934320566) (.w4 142782530836434722 45251245122588678 280990764522608826 24562787088539274))))) (.seq (.seq (.seq (.w4 182185849221219730 54681570721894230 64113598904992986 168399820136580886) (.w4 280990764287332366 133771689226739338 38356426674471622 55665157779690554)) (.seq (.w4 263675474869290338 138142935326461714 216953167056769715 54396823857072118) (.w4 492600654106314 64670853958540666 128004733594568470 55662439125811858))) (.seq (.seq (.w4 132370795556439394 144752464853407430 134197599762321534 38356426674471610) (.w4 142786576711750714 136305638559518674 129271525795892682 297877690996033446)) (.seq (.w4 64670822651498326 263820425724493838 131520563869714162 48485763504211878) (.seq (.w4 135749354255617826 62597213733853370 92258025739455389 36525490929601154) (.w4 143628866904721138 58298358 0 0))))))))
def a13 : List (Nat × Nat) := [(1520,77078355971778195020538019),(314,441056296786240257289812660615556851261487),(1095,747768378015625395287185809412),(1133,911230863313696810082971000880),(356,77076400432210960544301088),(810,77076400432214811251154976),(1873,77380661195623402308214816),(1196,77076400432210960544391200),(444,57675769156332001793442484246289697141074611672354307479610255510120541192224)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142500664830402533 129271800562651098 280990764371742846 24984986668703370) (.w4 97609494911323938 297875036756840198 178949247622516454 62597213626106946)) (.seq (.w4 85079009423198601 250023036550058174 263532061489827574 129271731841604134) (.w4 45251245131108186 133779351702935738 119559714594983766 205130247387548090))) (.seq (.seq (.w4 175609605717299154 96901611235644429 131242039525311726 500756738934010) (.w4 175574056385452994 135322073671736298 136305956176859826 68899047266913738)) (.seq (.w4 24981610830171306 131520714143105722 130678900562660954 178956806949504262) (.w4 274232556024169538 199602475345714994 53270700792284854 70383824868982)))) (.seq (.seq (.seq (.w4 138419539843423554 187252926961621946 129268764105710558 60032262449104774) (.w4 36523399065573538 63826403031842822 279013971235767750 131380144213662894)) (.seq (.w4 249746333289615194 187288480697746790 85924851704596849 104784435297324666) (.w4 39621724180253298 274231344847588942 67766481686698974 50177078622230714))) (.seq (.seq (.w4 127724830553347038 133780073106442966 158683533721177942 157416721255701330) (.w4 138419535448708494 185145071998699082 66643815730060114 353164472944398)) (.seq (.w4 263538692962058254 225251911593171798 299137533695034878 251009534710847054) (.seq (.w4 187252712231077126 182185849221219914 227227471782154022 200941872580600082) (.w4 175297421642898529 45251090512282310 148099903093278598 122233727836820186)))))) (.seq (.seq (.seq (.seq (.w4 246081635200602586 130394969009099990 43278403376451786 253821475441016842) (.w4 51166592019144002 71951489898754 200906894274797878 142359867425229574)) (.seq (.w4 129271787676307410 251009453106597722 136305741446448390 178949445291414730) (.w4 50177078739141698 138142935330658490 24560394892910671 119559169121682694))) (.seq (.seq (.w4 71006583518858166 142505586897000134 135745252580593626 134201589922078322) (.w4 45254036964710982 178949247726716806 297877691059471426 236654182005280598)) (.seq (.w4 50177078632586206 135748241999601458 178956806949504262 275112165326390338) (.w4 55247249065711045 138557253690920842 45251090512285530 138139306149091514)))) (.seq (.seq (.seq (.w4 23997036752045459 153935856502903062 56370657663459481 211817281166262) (.w4 138276354037317634 226802582593569298 52991257215434758 240313416763638246)) (.seq (.w4 124206127168689154 48210829783400562 278312620337988962 130679102479990842) (.w4 136448089739822342 213573268333594002 132367552737906378 135748104560640390))) (.seq (.seq (.w4 138564632371732754 182188894222095326 293791227311595003 63269516772085598) (.w4 56365937737929590 136137298176839298 69740272447984482 129689606524962426)) (.seq (.w4 293656279438919142 158122418735615882 153904683684925674 45251635973132306) (.seq (.w4 178951945022807666 135885414421958306 135320626336566082 13725944651782070) (.w4 13163020517442626 135748104560647986 153728762753261842 70863698494296590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69737562291375026 174588043415587742 270006973923003034 135320626336566082) (.w4 133212055088469942 133771384274223494 90708070842572594 129271787675782710)) (.seq (.w4 297875036769687738 275079789769985878 81138900977093139 121674033506749746) (.w4 143204768959370506 148132612538175478 107174898137369922 80293951988764042))) (.seq (.seq (.w4 104640450813691842 192742904535255970 136308421569743938 131662009921111974) (.w4 135888979352162310 274228377014047802 13163020465539602 132366633615691426)) (.seq (.w4 135748104560640390 3979135930802450 85924087158476286 104781188302050818) (.w4 126456982074493850 139686606753923187 150804383000235914 270008953864781938)))) (.seq (.seq (.seq (.w4 135322395879350430 131804697460411138 13159382523252426 138559916497633998) (.w4 135745531747831386 297877690931940994 182188894222095326 25300331894480498)) (.seq (.w4 204565158513805753 142502966940733554 121497897945731034 191195711310464558) (.w4 185005460821056878 135042389709489254 143486651847614418 133778015824056298))) (.seq (.seq (.w4 232291745179046034 105486477770295358 104501023336238586 69737557996537926) (.w4 78745135252966758 69597357395478974 144612113812756150 138278999817523206)) (.seq (.w4 130679291487522654 136446165505737990 133210221026807458 90711571283116394) (.seq (.w4 222721020376194674 138137991867867410 180672521884472378 55247266245580229) (.w4 135038382470536558 138562377533165274 130678900562792282 280986293439628550)))))) (.seq (.seq (.seq (.seq (.w4 38356426680500942 131801046663369786 275080511496192386 207134773045038934) (.w4 58200300984274649 243832172018335750 187676062920809470 77759839645796294)) (.seq (.w4 182189036053008334 48628699951730306 205128928707284642 274229764190314290) (.w4 297877691010191122 133736561868742282 58480405862093818 70157653152303502))) (.seq (.seq (.w4 105485975435675586 207103982428556902 131806170552795846 142362229509521794) (.w4 144752911395393490 148552561583787610 222718456275996438 127727665451442450)) (.seq (.w4 56647610271336978 138135015366004518 256357493809583162 99152590771785394) (.seq (.w4 135745471657741014 138135015366009106 139125214708995130 74842003544842) (.w4 18795212886186750 235531593492137538 99294427772683822 135745252580854486))))) (.seq (.seq (.seq (.w4 182185849221219590 138142935326459238 243550469363506295 243124013417825810) (.w4 56365937670686494 55668864498337526 45251318137032342 143204914000266598)) (.seq (.w4 69737832907349986 124206715631504282 142360099301822242 178951661505679374) (.w4 71708518678856770 135885414432448306 12740807977145402 135746820365424826))) (.seq (.seq (.w4 138137884476252434 113791600400308979 104500782771931078 63683719983043439) (.w4 158824057381783158 94790853912760054 175011668989905554 242708329293481518)) (.seq (.w4 133212055059635318 132365091721249154 45251090509794906 38356426905163962) (.seq (.w4 275079789903941462 205095218738301458 143204913971956482 69737832907349954) (.w4 192746550962490906 110411654337989382 179537910 0))))))))
def a14 : List (Nat × Nat) := [(1247,277703646022348505361520769553359560646700),(1330,4543574225771053984121119226200093),(1681,111225861386500695673659437),(1954,900809543255695392),(1093,316946806011837552442651041806),(1232,276131188216676320859301156114604569395832353269579787),(2087,82513910064132054344663087),(644,7379494861736560697421),(179,7379476841837137338385),(1673,38882515334657222251019477166076583965),(1283,60452674288353471999385677),(1457,4138106793497819748127358825242769),(1369,105325098507153491648543618872571752889286604624174102561569194048)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133212192583651109 12740760701831046 280988655539524622 144330638752285390) (.w4 182188825674321498 274231211848175378 66365496513633930 67772322857682546)) (.seq (.w4 152915410908417830 2752865857772826 138419264770220454 297877690931941138) (.w4 55803584678134458 182188894270854082 130675975807999259 85644252904463727))) (.seq (.seq (.w4 287885140302959010 129691032234296946 234828125272342530 48491527361593410) (.w4 265083223487352610 11611240335478434 97748703399706998 138278527365615634)) (.seq (.w4 135886578471472990 274236086566061318 38356426650623626 182187446948136498) (.w4 244570786143997618 157873469563018305 10907161830036025 196117760897784758)))) (.seq (.seq (.seq (.w4 11615539575460230 142360034841396310 222721299551424354 17804042004930834) (.w4 38356426855485190 182188894270854082 52848952172511563 24562679818949026)) (.seq (.w4 233983146067788495 197244077423003358 173458960840982542 25264155183482494) (.w4 197807594407399198 50744465464170778 142363410631558490 127297601786945138))) (.seq (.seq (.w4 99431106400815938 136308048024899250 135745536096672482 244535515885145894) (.w4 177964257002721114 297877690931939858 138420879668351966 252666366663528066)) (.seq (.w4 278035594862198790 129274772681985962 45251090512285530 178948466193012922) (.seq (.w4 90710742283125826 117699115371794262 135745252572990926 136272868906049810) (.w4 287885020098793914 85078425263343850 158826338060274290 220328388584213966)))))) (.seq (.seq (.seq (.seq (.w4 356127972726866 6548268250236350 180221687629549550 58056170571760026) (.w4 48203038627268034 254532322592886374 145878884432419774 127300152966844458)) (.seq (.w4 135327506874171722 142501060182743846 138278527371382790 148552561666625374) (.w4 222718456275996438 24567086486987026 177964257015567326 262127611648215570))) (.seq (.seq (.w4 143487810619543382 121953554308470770 144330707485396130 280982797204887539) (.w4 150805714268261186 136453389729467030 104499687617136518 135744342113978302)) (.seq (.w4 68472948004818610 131664136144230586 129271371015985958 196117761119521311) (.seq (.w4 257057737740058630 133208533275443850 138559139019296510 50596830147186522) (.w4 50885086812511534 17804673131814538 67769264813182726 222724537891753762))))) (.seq (.seq (.seq (.w4 178951661648678674 182187446948136002 275110820957851354 135038674519269137) (.w4 133779377311124750 99437566146841118 68895160352837406 244535404023056262)) (.seq (.w4 177964257223970482 38356426883140114 135746867561303642 279822482803466514) (.w4 279895577681658706 92115901107079729 142499878890440638 297875036720402398))) (.seq (.seq (.w4 91663659237576438 105346530682540022 144330655980390970 2611428345022995) (.w4 280983780812063118 94931458259358638 138419548448164486 244675926868957370)) (.seq (.w4 24145569677640770 134758913271597978 216635589656383318 45387919633743874) (.seq (.w4 280988406531169494 149255475981127370 136168830915906982 129271611584483338) (.w4 131523076394260666 244675608998120918 138137991889093698 23264870423532602))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185849323018061662 91417573631268326 127445795170749326 116886085524198318) (.w4 90707439498628226 124629842844782434 297875036635732778 17804028983316018)) (.seq (.w4 244570786025374794 246085483558017241 52854522670678662 20477306724877234) (.w4 98872124988920058 38640981221514022 182188902905348602 127864223958634258))) (.seq (.seq (.w4 244567307095310802 222014261934234425 154182928709390426 27655807707454370) (.w4 138419535436907158 27690601317076530 280983780812068001 262126469245766182)) (.seq (.w4 112663926508686774 177260994858519450 138560169807776274 138137987524136538) (.w4 177303141289630506 226099918401640977 20482714100892086 138556901246959738)))) (.seq (.seq (.seq (.w4 127579703742369630 24140376951033406 244535515827736354 138137790025633554) (.w4 287316001507541779 123502938009313074 97463478857436058 222721492830588662)) (.seq (.w4 244675608987766910 132369167759901762 135745252570240950 156823763431399698) (.w4 1482869713476014 633325371719982 197947919488587206 36669131559999046))) (.seq (.seq (.w4 133214550464462926 136305737114125410 24143941884647362 138419264853970478) (.w4 138142935245461690 244567070871979074 104785582053592021 171881450667836190)) (.seq (.w4 104364151272181734 189225992161100575 131800810321285626 10063587442624858) (.seq (.w4 12744681943269566 114212275112313870 136305737172979250 138562068299978690) (.w4 97607240061879394 135742478125174534 129272943016091922 83955268944236374)))))) (.seq (.seq (.seq (.seq (.w4 90849993903115954 38358432503893734 260192647233347858 257205158050594937) (.w4 138419535320122466 246332312017767986 259168220280455174 132364026559797994)) (.seq (.w4 197250111961896886 138563996794553610 136305737258045274 129271525676357570) (.w4 260192647384733882 161924255071803921 84235409022189726 127157435299206494))) (.seq (.seq (.w4 90849534215393122 222723605947024738 135322073790222026 297875036635732778) (.w4 138137789917892374 189259299577303547 70572764500473 189225592522349782)) (.seq (.w4 189788568417141858 29914655545696050 135888841913208674 38358432462083130) (.seq (.w4 297875036726037206 260192647335055078 220187341871451557 123500322248528722) (.w4 104501023334010138 260157359740487614 144752915683412694 131523076394258010))))) (.seq (.seq (.seq (.w4 182188825573264854 244535481353309758 38358432506122002 149255857223344402) (.w4 94932746827795682 116886085524196238 90707439498628226 144752915682888438)) (.seq (.w4 124627059723931226 90851608695082158 38358432506122002 255936664244166930) (.w4 197244347992578334 189260953105276722 33431748439514677 48625861139011583))) (.seq (.seq (.w4 213010253935608026 127441818118853914 222720251547289750 135744080036172858) (.w4 297872064710512470 12742525992863895 352210951015974 179370811708080966)) (.seq (.w4 129974440019955402 174872082504817274 78887049551351214 69599058202396906) (.seq (.w4 104364151272310726 144610129466952610 129271611584483274 114212275116382394) (.w4 77374576803909398 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1883,21103786612796027331285044880963133471),(1121,5801048949505854062460397504684039),(179,33616455696942519481411374462493935645043231899660),(883,77076400553846639162228813),(1532,10993699906952732931105122197799075),(272,109962102448205),(1988,2190693377603350641700329992069161),(1948,5192792091981455016859008940744756),(644,163816975730187618384896052),(1737,42373199318031406423330967429524594729),(1348,347128061451694181268649810400790225084561),(199,336005075116487683642319624663201950804648363044339770),(1518,1967586873474191936074110019444750),(1848,42373199318031406423330969079328923689),(674,5172509682377581935969330254159924),(1535,10506674449765595245533176359280669),(549,35313820392318115167576047008677784893009387875333318251267198100304265376250280628527142)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 297872064554670889 10204303312883270 16396830285168646 127582448145208378) (.w4 143206545940516694 74804103282368106 169943152220375110 110416975669955574)) (.seq (.w4 12737161579536178 144752864152456742 114212275201314394 244674896076803862) (.w4 99153600055542850 28960954016927506 2470424624830993 280983780812063426))) (.seq (.seq (.w4 48629022152527714 255970522734074042 70025260743988833 144610043539949502) (.w4 73930727121031130 186127963567491398 126455921341564918 216106478658985066)) (.seq (.w4 99294337578369846 226798468999088898 128564874669523794 244535481353313506) (.w4 127582478241038802 244675608998120918 138137991889093698 117307949135926330)))) (.seq (.seq (.seq (.w4 2466864120272482 52431404067527510 64809615535703326 68189114906248990) (.w4 132367767599514982 99152590737703734 138278527371382798 114212614412376250)) (.seq (.w4 128572785946598186 138137991714508362 143204913985066042 69737558029437050) (.w4 116043369980955782 144329083989991070 136271404299914710 132371199245485410))) (.seq (.seq (.w4 185849056738874822 192318419935756422 280983780812062794 219204069122050170) (.w4 135888841913208674 38358432503895098 124345571842793746 128708648839089918)) (.seq (.w4 242420325843507287 45388598068583566 257236846448152406 48204086602305781) (.seq (.w4 251147390147563110 154183903763170502 182188903057661550 107461548596331586) (.w4 222725001684518338 196966334887305490 9472961650823010 48625036361535358)))))) (.seq (.seq (.seq (.seq (.w4 24140574596599474 259731036916620910 297875036769687738 39058881597345354) (.w4 113755738352586442 151791439339916686 131803692326916386 12737140007571122)) (.seq (.w4 91412286626532902 196963307046248242 138560470568865482 124627059793006170) (.w4 38358432483839762 135043180038660370 219237746066791206 143202801897775117))) (.seq (.seq (.w4 132366797034293182 144752395878206342 124627579484048986 38358432483839762) (.w4 133213592690041106 83956170787360598 264803694165394231 34693330672223602)) (.seq (.w4 196117980146111918 63409576585662310 28925593319047386 59181984436653038) (.w4 71105340442050 91413661115686510 196963307046248242 129271611582254794)))) (.seq (.seq (.seq (.w4 182191475590631258 38358432506122002 128567696497123602 235108848626992535) (.w4 211129876547034 4292628690829314 48625220988377834 200235646804889442)) (.seq (.w4 126175116187869173 290700959681285018 138278527371385090 244677683467456638) (.w4 83112283701838914 215322020351762 775664694132862 71981733576842))) (.seq (.seq (.w4 104330535700988026 188802512538635698 249601957953342070 139830638405686714) (.w4 235109484065398854 70375208322526 142363367556579454 110412362937208666)) (.seq (.w4 200203116679595274 280986624080413378 244676017015687290 129272943016084546) (.seq (.w4 124348260420360378 297875036827750142 123359253156302678 94226920455342998) (.w4 83114358141816482 197244348178173618 219200173635346226 135888841913208674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 244675926818100282 131106060827690050 138141307452198350 133214550464436311) (.w4 222721020262023558 50353052246937362 213570365030731441 70375310689402)) (.seq (.w4 242420454692690966 45393859414394262 222721020378811914 138137974709227282) (.w4 129267449855771771 113792316350369626 104498442014755542 84234262453752098))) (.seq (.seq (.w4 213994836526305294 135744097220366086 182188894312926198 255975397280258858) (.w4 265501501699594769 59040490968391338 48488065629097826 28080304238725010)) (.seq (.w4 276201433419287146 222721114977406626 182188825573264854 135325625678368206) (.w4 244676266086829658 138137910284715074 117168793299360875 69737562332269706)))) (.seq (.seq (.seq (.w4 230036307429886882 213995759962624014 12744552234715686 76354152833552050) (.w4 68188543877975030 135325625678366050 135041414802643030 135748104424856358)) (.seq (.w4 244675608994188842 138137991889093698 161217444207367226 198513515241605846) (.w4 144612113818520802 114212275126865874 25552874815588866 115624743970210834))) (.seq (.seq (.w4 178534362472846114 196125208363597950 45389375447702726 135886264941485874) (.w4 244676266085651514 148130576783574082 106331117514329010 138142935326459238)) (.seq (.w4 198518982808212259 172336342441203630 142641857659606206 182188825600004058) (.seq (.w4 135742478125174230 78885542000533778 172195879784090310 144329509229367270) (.w4 136308296987905626 126877200642182998 86349233158293858 117730085234089966)))))) (.seq (.seq (.seq (.seq (.w4 198515538162683534 133212785217700202 213153117508669586 144613471029761634) (.w4 222724009681817546 114212275112710270 70442297752620194 116745180495939738)) (.seq (.w4 69878484480755642 89018598246123998 143766065282092010 105346530620542950) (.w4 135886801765992382 244535494237557818 297872064710512402 138137884357890054))) (.seq (.seq (.w4 25552875897915547 138557442425560446 297877690935086682 107741180114603862) (.w4 34982287696791546 174870459058295238 142360008960317378 71426944781323866)) (.seq (.w4 74381912309565374 135886801765861306 244535494237557818 38358432506122002) (.seq (.w4 179377197139468562 99437458844488554 122905435987578830 184441789327151250) (.w4 131523591786401006 179408676061121710 178533022378950781 45395749447210438))))) (.seq (.seq (.seq (.w4 83114061893537482 99150443432054310 179375987079190226 151791804441757026) (.w4 143767714617821338 113789444168683634 71426682759875506 69596824819402986)) (.seq (.w4 88737690172852158 244535494237557070 129271611584090126 182188825674321754) (.w4 38358432493538858 244570786177290002 149257417238318501 116887116459216110))) (.seq (.seq (.w4 69739185821256834 86773232259762106 134195967640535862 144471436418682834) (.w4 135745110834744922 297872064710511790 118612078275268374 143486252505961885)) (.seq (.w4 143660980474808254 280991253895257833 213010107902136010 143627239085513350) (.seq (.w4 222724009667399522 38358432483839446 99432730057314070 130396901523263266) (.w4 297875036827749930 66365311968055126 199782312894464122 199816303387021194))))))))
def a16 : List (Nat × Nat) := [(542,2843682612967832358450095754993973605772173424),(1827,1967586873474450185984243790913550),(1947,4056885527267145500946007094198303),(1085,42373199318038965087841550104743485473),(205,505139989440651824722577957009),(1422,2190740420836000729140565492506638),(357,7379539892229504245777),(285,156559878551189550738415627),(1962,23020390416248496574958975624467987270077513965593),(1818,2843617270279068185782006149547591326885167136),(2100,3488978052924732545311602729263121),(1495,184318708875652102443719678576243713122048179858260843233134485652),(1737,77076400553835640354611241),(842,5172598817083020157770127962120236),(1020,74608114186757444635102043022711816368),(1697,631409873337080142822069870633),(1419,148380725810364950817700373903880812085259)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 20588955503498797 34555818868672294 94790819553935826 17807190079375990) (.w4 148131169471859319 69879377817438370 104782253453674438 131803533422168986)) (.seq (.w4 133210569092563342 17810815094822618 90150936360457702 135326385879845414) (.w4 136312265531267010 142359588033463850 129271611584090058 127584093236694878))) (.seq (.seq (.w4 38358432493538970 130397498749030162 118613980946567050 138556476228833649) (.w4 238941286643079354 76354152631180909 124345571946471218 211821561188094)) (.seq (.w4 246507695898566942 138559959286088186 127586000121305274 139686211487207306) (.w4 131520353298357538 135320162522697566 244533093393831874 132367553003065106)))) (.seq (.seq (.seq (.w4 33256755461557546 237354764110595934 196118525401563654 131100563372838654) (.w4 174026016795329238 116464276763254578 116749089018680590 143485213123873918)) (.seq (.w4 209912092103086054 154462101529366642 246505819074531662 136310788095935458) (.w4 144330651604813354 227224899170406242 135745110831077562 297872064710511790))) (.seq (.seq (.w4 139967411626250006 118575373583847298 107740175046512470 88596377140797534) (.w4 144330402589772250 90851608695083018 244676339142561510 135292809057469506)) (.seq (.w4 12739390602545878 275777236712622518 142782530749140218 114212275201314394) (.seq (.w4 134195967717871382 38358432506122002 71429645281501458 290842885744331190) (.w4 131100563268900794 112663926507246418 129698363866941374 46093136111410006)))))) (.seq (.seq (.seq (.seq (.w4 4292641571274774 13727924534449106 291541609264127794 132371130558384662) (.w4 139967686464572714 124626531532344954 129271611584483334 135748104516079450)) (.seq (.w4 182188894312927358 127587623528110890 195134995223976743 135042887975112350) (.w4 261987453936799434 39196608167090434 46100579129039742 4292641571274774))) (.seq (.seq (.w4 148552638777201618 244535550157852438 38358432503892502 138142935326459146) (.w4 195168470167524838 142357165656973341 80897961859158030 125471630726729501)) (.seq (.w4 64108462220709350 257197762240913438 143209248551936238 105487268170895350) (.w4 86767335253281342 104503540199262978 93241543230164326 280847286632515518)))) (.seq (.seq (.seq (.w4 142359948888969090 144330651685425166 136450555003080282 135745402854644518) (.w4 297872064710512470 280983153692186086 136307712907056555 131661971324868242)) (.seq (.w4 261139124926743166 152637324502433798 90851608780148570 99153462559841066) (.w4 71951481112890 196118259290022126 39202187334982738 213573268319309662))) (.seq (.seq (.w4 138142935245459034 130538403652997363 136312033627016338 152631285782480294) (.w4 138282367119983122 38358432462081886 242422859962584626 39204442150600826)) (.seq (.w4 135745252645080838 138142935326459146 287285057200133606 70020858344183218) (.seq (.w4 86912565294080414 39200048516497466 142503224650043142 138560474794102746) (.w4 182188825605246554 99150731152787990 138137940349488914 80608614318248179))))))) (.seq (.seq (.seq (.seq (.seq (.w4 234827373646126357 40182161621320942 46093140238206142 211129895945410) (.w4 4292628690829314 48625220988377834 80576277412122290 45393859414398378)) (.seq (.w4 138278527365619506 136450555073075386 53521386121665318 233842846670980278) (.w4 104469538030292786 174871734579301774 188663827059280406 144610730777580446))) (.seq (.seq (.w4 188663826912612370 82686244491434462 97606853663983558 177155862665170958) (.w4 149539162758914001 148134657010503654 79167360562564346 69737583799372934)) (.seq (.w4 293369963863934918 142358617482794198 144330651685425098 28924841772257290) (.w4 134194365753264662 297875036677803610 138137991735740406 215960783393850)))) (.seq (.seq (.seq (.w4 252701867901652606 95494214857986338 194292125038221322 51863721031963582) (.w4 293930246586959162 136305947604354798 98730378217197302 177123504372780618)) (.seq (.w4 138419539724275578 135885332931615034 28925593319052346 134194365753264662) (.w4 133210581998833242 293969644590010130 52855394636471209 62423834276331522))) (.seq (.seq (.w4 222721299549587318 221486818576245010 135744337723593613 134202285480811306) (.w4 248058109550366550 36527556538729950 134757354251816558 75508164397043486)) (.seq (.w4 182890704844294790 118013900968102802 74523014874467226 97602047387305942) (.seq (.w4 142224202228502278 107738406502469470 244674895934066354 83531644391326786) (.w4 135886110260399890 277468118030947386 138138009068968122 232994590771159203)))))) (.seq (.seq (.seq (.seq (.w4 82264019141069526 234822623308225386 139963498948401302 138560474794364418) (.w4 107738711435710298 244674895934066354 135743856702194754 182188825533686034)) (.seq (.w4 260969272886103842 230886028015239170 39621569429308430 75508151562997494) (.w4 182890704844294790 118013900968102802 74523014874467226 97602047387305942))) (.seq (.seq (.w4 138419660068163334 48628090142003326 244674895934066354 135743856702194754) (.w4 67207710651385846 136454085466197794 81596774508468398 66077283761981297)) (.seq (.w4 147845927723795358 242846665888043110 139402172450542478 137575088978857594) (.seq (.w4 222303833032037830 133216500383287158 182188825595809634 28925593319051046) (.w4 134194365753264662 297877691010191122 141375958050901846 67210627029206610))))) (.seq (.seq (.seq (.w4 138419574103546114 72080336946554 138278810741579838 196016515808527931) (.w4 120685615456522354 87751947915954118 174869784664017338 144752911397096934)) (.seq (.w4 176701162080537110 87329748335528654 142782530671681682 96903153224163475) (.w4 153476032931992343 143772198464068014 91975159266219854 97605706794600378))) (.seq (.seq (.w4 221454567739295154 47078272610010682 49337352333623582 127297447095370862) (.w4 28925593319055054 138278810838832554 67204923209881914 244676218978635554)) (.seq (.w4 222721020376187970 138141307453514002 71849775803438507 128713419446914226) (.seq (.w4 214956900944294 249746393338680274 45396698376900814 49333233660534578) (.w4 138560414662856226 148555353312661338 4744992196470 0))))))))
def a17 : List (Nat × Nat) := [(1419,18112293334200091121383991277477019659),(669,2230337248582029092772169067047149368372437004),(2071,4827797853820941760563019321294892),(1310,1341998336735773791838568316972),(1737,9408740301981889437737),(572,2576106203608278000378976076439566),(1661,3911160135477952339975),(139,1342003778672912547388702613562),(1258,23204026053685459052418357412041078950033244782737),(1573,5111662445404348207666622982643741),(1392,10304716951355429921072875671732437),(1690,628950013407313292760158937251),(2084,2631765635410999472427413177460180356080025644),(1221,1332080913184318905143168041018),(1386,60453301477608541978460201),(1530,40047496580520835370654754325014913070),(1104,486904815785688533012822404205877357689002001644526025313399418595308788960098290448044728351)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 237920883785666881 110974179097778982 143205649376937926 129271787641442418) (.w4 155869476395355086 195138087566380786 138137987441691158 155488830594554666)) (.seq (.w4 135323134483177157 222724009637907202 138138004773998354 81422227036217031) (.w4 115764205691142542 62418139225327382 161218922599489550 277185135728333570))) (.seq (.seq (.w4 142219576604165386 227225092456517586 136305737150959742 69598667385411770) (.w4 92114865905928662 143204781906135750 88737114662441074 135745402854641998)) (.seq (.w4 144335384642394922 182188825533943386 81947055939587826 186974978179145698) (.w4 149962427589921174 86908686883817798 188663347055757310 74382286027034598)))) (.seq (.seq (.seq (.w4 105345697360578514 69596824811408070 88737690172852158 134618897417969758) (.w4 134195967769777578 144330634507521998 182188825587290130 297872064710512402)) (.seq (.w4 138141307453509162 246225344754652587 243127900363620538 139541303688758718) (.w4 169104259156349934 20901116910312318 633677370296154 64670853731778574))) (.seq (.seq (.w4 62418147829155614 138140779174367066 64706111163401782 225113725143813793) (.w4 104219939217282390 244676266086830950 49330540560581698 64849013547538618)) (.seq (.w4 200629443881668873 132367630165017618 127440357732192462 51863570552391474) (.seq (.w4 49337541312184902 138278810887849070 55947049430486878 297877690952385890) (.w4 24140694991081254 188663826949445034 213430525042429286 71712246532872118)))))) (.seq (.seq (.seq (.seq (.w4 204004450477084362 69737940266060698 144752919984931374 244676266128248410) (.w4 64673005629277250 136450950050418466 297877691059477286 75509683855789910)) (.seq (.w4 249035309951687086 21040802117517330 197952377828082246 93242183345046190) (.w4 83534212721609174 129271611582253046 244676270435012446 55947049422881858))) (.seq (.seq (.w4 15414682785088866 132363691640819446 135323237739596506 136448854115551022) (.w4 297877691059477286 211431888946270038 234828447294365050 133208421670000542)) (.seq (.w4 128707416079016122 67204124353173158 138560217013749090 297875036769687738) (.w4 195136743342804774 493218128170506 231307523172668046 71847593773829754)))) (.seq (.seq (.seq (.w4 217377905053863586 209914351324694874 121813508211020230 74381938082384814) (.w4 171912965984552914 129271727533525726 107737337036213802 204002809914134294)) (.seq (.w4 48625972833226514 132363691827468474 246188263249088342 46099857555785474) (.w4 18225506900444082 34973555949240606 135319329166006942 48624885990493102))) (.seq (.seq (.w4 222721295256719026 138141307453514002 234788526629131690 20342603660729470) (.w4 15419806618550854 126171895080879214 130398744282336794 204144114344988866)) (.seq (.w4 89020982033323458 92115901024112010 104781188302047466 83952946361076634) (.seq (.w4 142641857572965294 138560474794102746 135888841921728090 127726733315216442) (.w4 135747533190403498 297872064710512470 130401823629151151 195983186877024354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93242183208474446 120826855425119826 70019024403893170 104500782804174782) (.w4 213572173099635558 144330655980130318 127583066652479506 107737337099000614)) (.seq (.w4 38358432567463398 83533259300603894 297875036697988810 160095525694705494) (.w4 70019080218675278 217407424247695294 231302704258548013 17807404830888278))) (.seq (.seq (.w4 135323022893451894 217375027308466882 2746504966772398 201047541731100006) (.w4 105205337798936902 91412286674243046 135888841913208782 244676339142562874)) (.seq (.w4 127723164347728962 58617800818922922 237354244559012138 99012952794530310) (.w4 295620801666812638 2607541343817290 13730012048065238 280983780751639910)))) (.seq (.seq (.seq (.w4 138142935326463654 105240685433394602 194851372657607249 9470543564839514) (.w4 640905767223522 10661489680252930 9499915815420193 159811616486396882)) (.seq (.w4 15419776605421870 25543933712335878 48625221233481158 138142935326459146) (.w4 157107244158226010 152207836465922610 269162020816619390 52707639171159266))) (.seq (.seq (.w4 46092891097990262 4855445495939094 178533344445530238 90707439483953254) (.w4 196120900786523894 132365091722173822 227224894875438946 244535550023899946)) (.seq (.w4 138142935326459146 204007564297044042 80577672158614954 142643962251382474) (.seq (.w4 182188825587290074 222725981034974994 244676339243880230 204007564550669378) (.w4 134618158683559603 274229871663681871 136304388585231310 83111472089595906)))))) (.seq (.seq (.seq (.seq (.w4 39199455931079546 155870670406353402 88743892213108486 134759162399229886) (.w4 135886269227798370 38358432503895098 222718460677000998 25543933722042642)) (.seq (.w4 105207227707760434 247488898368970355 17804488457523542 204425958638423602) (.w4 135888841921732710 38358432503895098 138141307453514002 280983175040405038))) (.seq (.seq (.w4 291862735402374822 156155796092027461 127866027584062554 2607541346307938) (.w4 75476717676462806 83811096580527882 178389235526605650 167837012041343322)) (.seq (.w4 33285822647042182 70388071989254 20477946672775754 138419539731878334) (.w4 148557509383755962 127579703742369558 25548069874634534 15413965581393714)))) (.seq (.seq (.seq (.w4 118151975553534186 71430114431141826 143769570029014990 105346530620674022) (.w4 144335200005719998 274228050594565722 212722233611690 234824976980581202)) (.seq (.w4 138556699400405514 127579703701606230 15416980791689942 181587187703553650) (.w4 83813196553323382 281127739565218346 135324358582930138 191337136005513814))) (.seq (.seq (.w4 71427236818390378 291821890146601194 25547064742977138 127725496499242250) (.w4 144330638895551914 135746867561303642 198623244149530898 268886683164149158)) (.seq (.w4 67068742794026574 248339134382277842 633342321559010 23433519830466566) (.seq (.w4 196117760906822282 138419539723227086 44552505570166138 138562068368785410) (.w4 131766172607255518 12737140103911874 297875036807433766 1675094))))))))
def a18 : List (Nat × Nat) := [(1969,623982233064460862224360644625),(459,2832537665943275419416147759314672387350667280),(1384,1739583359366822259803670557632548335851241483),(75,50015367659776725842012452086926639115),(2100,403615603755036243028212949009),(1107,8722032879238444567575555669033006),(1452,3306347225439199747792157471481873),(1737,900824390018113577),(162,23203278879350714052124602177471110787902810087430),(12,8275757968839822253504584340480031)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 1767033314284661 69737742687215598 287319695042087442 302801849540608438) (.w4 296604258877640742 144752911394865838 135886578473963098 96620217917310018)) (.seq (.w4 222720144203515258 138559121869051358 178950772438794706 297875036827749154) (.w4 260402487567912790 196090454573652158 56933466095157786 51866843516443882))) (.seq (.seq (.w4 67202539654676482 28925713656120674 91411947306818154 49334500550319922) (.w4 100562396604862246 129271611543063334 135746867561303898 297872064710512470)) (.seq (.w4 276023859207147086 195281212962833958 244535318186887030 239752296452261222) (.w4 222717464091889414 138137884366545170 210897052822571707 11752596080369170)))) (.seq (.seq (.seq (.w4 34979757708738562 196120638739780546 48625190928456350 138278527365615282) (.w4 244676266171373754 244535318337356866 138138008866590470 83956141862062779)) (.seq (.w4 125190353269230118 121639193728060170 209914334144828730 105345697376964722) (.w4 131382862887981070 290413832302267787 3909685236269166 2604423341474166))) (.seq (.seq (.w4 69742244002333962 237919758624820618 222721020378811878 244676266171371286) (.w4 244535318337356866 133210981350443250 66359307494854486 290271471453282366)) (.seq (.w4 49332709602952458 290451207381129402 64671665507471077 48486115855769394) (.seq (.w4 136447943569116962 135746867561303642 128854260923308842 133210491723127590) (.w4 202178603006136150 220325253132519202 16397624675599022 276062541635096214)))))) (.seq (.seq (.seq (.seq (.w4 63408223670833022 132363996716663786 129268454773687094 100983268991110918) (.w4 196969964267702822 96619376151564130 182192141301649098 131379615986159378)) (.seq (.w4 138142935326459234 138698334732583911 240451933920497534 297877691022377322) (.w4 50493802526216022 90709900482513817 55951692289215226 132364490492154818))) (.seq (.seq (.w4 35116084383122842 135040079071743578 257206334956702518 101266084051621342) (.w4 244535318184004282 138137987524138042 35158278050749226 94788826660933821)) (.seq (.w4 168533612729928210 74390982431082 23855715105439762 177963290817404526) (.seq (.w4 129268265748335370 80576341813301086 100983268931341978 196969964267702822) (.w4 96619376151564130 182192141301649098 38358432503896250 138134916542046482))))) (.seq (.seq (.seq (.w4 9641576844526567 5137225420315226 196121948483296910 7677531126045910) (.w4 35118042806681962 100984609071633886 142360034747943742 182191475590500194)) (.seq (.w4 244535318337359634 96655685713465094 9253771187912977 2751139375550181) (.w4 38358432497864586 101125346509262598 96619380406948922 138142935245462310))) (.seq (.seq (.w4 134200455915929851 244676068465771498 101403819354817602 297875036827749050) (.w4 252417836137549654 146726539160651346 8099571974213702 138278810713266778)) (.seq (.w4 297877690935086942 18653701405380438 52854496989352638 7709601716830870) (.seq (.w4 217095592286509 7811499919343882 16400137327415138 29906722929154739) (.w4 9360037443339190 16400137327415138 56928324984013727 302804413558489774))))))) (.seq (.seq (.seq (.seq (.seq (.w4 248473029983804246 146582314056355914 246079745531085727 248473029993766070) (.w4 240457165144526922 13722319840676390 70525519862790 138278810836992218)) (.seq (.w4 128846341195763550 101125346509262598 135040714727953466 135748770114374450) (.w4 8805183527912806 252452085371044838 199220836166730677 248583669422818130))) (.seq (.seq (.w4 33291079696582398 9363761179952051 33284418148303134 196117928411207198) (.w4 8797164851630122 138278810827687270 80576341814483130 136450554889835486)) (.seq (.w4 96619363225766722 138142935245462310 189505508630102267 80434698105982954) (.w4 92396529844815814 90712125275572798 134759162384681606 129271787676438482)))) (.seq (.seq (.seq (.w4 135748770114373918 75118902973767954 226799465359672245 92429845868905226) (.w4 24145054182084325 178951661490471618 297875036689992506 8801652986026790)) (.seq (.w4 74526081562477251 98870853740988374 129271723244324950 126452901841538834) (.w4 297872064710511606 182188894312925174 211734440938170 15411809600606654))) (.seq (.seq (.w4 28926984912569170 38358432497863206 135038120515669766 96619371856595762) (.w4 138141307603848978 8832035464221754 27374328531588577 14007402398155602)) (.seq (.w4 499979295851338 23855727982215186 197243824172630018 138556325982962954) (.seq (.w4 80576341814483130 16399012044410402 101125346528136958 244540476442086074) (.w4 8832035625701206 218263810021677 71985814114998 145597409437883218)))))) (.seq (.seq (.seq (.seq (.w4 17803865873780774 16396675463315986 100843871584587518 135322043642874690) (.w4 127585995819780338 135746867482791778 127614888073437458 67208118783254233)) (.seq (.w4 63120783076298530 53411833310938478 254953469906066722 134194666309753762) (.w4 19211240779487762 129271611467039226 182191475590631258 38358432506122002))) (.seq (.seq (.w4 250267026123727122 56932984943609718 129271478523468394 38358432503893854) (.w4 146723304941358642 297877691171800430 36388810983968598 138419539665421878)) (.seq (.w4 142640354484329915 123359592383877074 94085955262548674 127017406580067102) (.seq (.w4 142923276730573150 244676017018178082 131523312605529154 297877690935346522) (.w4 96906716903083862 174451948754112202 129271787665559462 38358432494063454))))) (.seq (.seq (.seq (.w4 135745437256714974 214383703951614226 127441861015046134 225958657030817074) (.w4 227223619278933922 48206483274141458 135885333011957102 38358432547147606)) (.seq (.w4 353877432541458 138419797530052070 210336331890362238 267757231388429022) (.w4 352563348704894 280989905352066534 48910948139205122 145597409488995674))) (.seq (.seq (.w4 182188825674321758 297872064710512402 19214796890377946 153088785657958230) (.w4 154602319443857057 156996707801170958 280982758546674558 184014272693210662)) (.seq (.w4 147427009576902246 67211387260050446 134200455915963746 137289967516585806) (.seq (.w4 51866435418525510 129271611584348446 222724009675919194 133773768137707286) (.w4 135742478125174314 4671976710418 0 0))))))))
def a19 : List (Nat × Nat) := [(1850,314474552821496182111725674525),(27,196023746463677070292690939885954980233228),(2063,403607143119149005974007963665),(358,27086225354247144904530491678711341085),(65,703197093815527606215220822028),(54,10425562143116001482485947487821838),(1708,116844684366817852548635509809189365268049855790444806403325526027),(1415,2074075483526136902516640953195502281284624410),(236,1272640746621221530590073143322),(656,2074075483526136904993730031399878101706285082),(906,109962102153257),(136,495225282282365734968084521003),(1902,2576175536713696791421498950000647),(1494,5192913425520953966722726323576977),(1087,386140244138514936909245509760576370361155911768432678)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131523398396350717 248898446669549823 138560728062828782 94088329351368542) (.w4 123500322325469818 104359456906874138 97040622147536830 142220456901020366)) (.seq (.w4 106083950718028322 280983510092290149 133214550517943986 106049702812648818) (.w4 23432798298119182 73347524788510 137860223316729122 137571442493296466))) (.seq (.seq (.w4 135886578473963354 133772153288201274 136305737207451178 135323765957662658) (.w4 222721020376187426 280955065679421714 213574930465886562 182188825674321498)) (.seq (.w4 38358432506122002 28930127929909522 272403479660269234 97609456265004402) (.w4 12322039998254822 4292499837879778 302093020924019366 145597409438802334)))) (.seq (.seq (.seq (.w4 153056182796884498 222721299543035746 127582615645525050 297875036635732778) (.w4 153091418486804230 124343651928573721 262409112261824254 48487996784969502)) (.seq (.w4 222721020449066786 127582615659286162 135886578380774186 297875109740876858) (.w4 104501311078309155 94086887270455078 39478362405544286 128847956008701914))) (.seq (.seq (.w4 213995510765260246 106049702740168282 38358432496291546 135746867480432766) (.w4 165968479097786198 132372182742663238 124345636347385106 71775390341974)) (.seq (.w4 255653962024426786 135886269236187206 127861178777277498 213995510765257334) (.seq (.w4 97605346064666202 19214797048975122 64387711254630230 50321050177044606) (.w4 132372182734406922 182188825665803538 136305737124092714 222721020376192962)))))) (.seq (.seq (.seq (.seq (.w4 183846147174637842 194994627049885086 107174442958788638 184438641073129866) (.w4 70019024345041870 104782244824942526 135040491359505306 137860171776197730)) (.seq (.w4 120260860439629630 142359867245136838 142923268211675094 91272794656804706) (.w4 135322997150256858 124623718221021730 38358432483839762 182188894312931602))) (.seq (.seq (.w4 68189114906215027 280985683494768414 353812967658222 234824977053451750) (.w4 17944581720704010 136305737108886466 138559860585732034 135888841921728090)) (.seq (.w4 38358432503895098 135322988566094098 214379052502024738 131803945720023030) (.w4 10067933985709874 234828271064252538 138556604927901774 244677683467456350)))) (.seq (.seq (.seq (.w4 48628695739204674 135323040180014770 297877691016217122 164736066030899030) (.w4 85641611484926902 97608708834920382 135040491421372134 136446212620619466)) (.seq (.w4 135323765950579314 144471393468875298 135886578465443858 127582615645525050) (.w4 297875036635732778 231308673282969430 213573178029965382 48488207354758550))) (.seq (.seq (.w4 222718460567027998 216490114827362578 135326987238180206 45396702783668850) (.w4 47078272610009838 67209763519267578 131526443637212514 222721299551424090)) (.seq (.w4 244676017018178082 21330819910534210 19074024943190626 188521620685950806) (.seq (.w4 87472036357018474 104500769887029178 156574495289448082 70499765650158) (.w4 258612301126638506 144752919978377746 91275058113089378 21181647098810074))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114212275011653350 135744402078374698 182188825569730834 174268851140890406) (.w4 198374908017445490 117871329546799494 280847385416763330 493949197684346)) (.seq (.w4 156007795869548842 259174069971783502 36521796989814026 136307927783376230) (.w4 213994587478888114 110409214688171958 142501060043804622 129271611584483290))) (.seq (.seq (.w4 133773768106383546 19074024943324714 136448480452873686 297872064710513390) (.w4 21503211310092054 36521453605558285 45391699067866802 10066946205227194)) (.seq (.w4 177548744826066195 123218284640015878 69596816257781094 208370422289076370) (.w4 144752864150491150 213994836526303778 97604684544282202 244676017018179302)))) (.seq (.seq (.seq (.w4 182188825605243970 138138009068965650 119700813781440291 182504123481002934) (.w4 189790861867681561 50321578449241886 68188792846618122 182470309088532666)) (.seq (.w4 97604684544286694 135886578479861478 127582615694939194 213995510755826474) (.w4 129276473479073574 12744668096597846 28922372171563010 222721020511453934))) (.seq (.seq (.w4 244676017018178082 134202285571507266 49054841463607126 18796346705779218) (.w4 13162625336803858 170504122249060326 138556639273747034 138142935326461790)) (.seq (.w4 255229486106182175 133215834663492202 53128412602765678 246082477086412886) (.seq (.w4 18933399229242310 21749927115686398 145878922858529390 19070516077727494) (.w4 222721299543035746 244676339142562874 177083528042316866 22030100851134074)))))) (.seq (.seq (.seq (.seq (.w4 48489624700127006 213573178029971642 85644179892274830 97604512651872190) (.w4 127582615645523526 244676137374256930 129276473479070786 140111910405508950)) (.seq (.w4 181767287448476554 138134555677754846 62137547820732254 132371555669181990) (.w4 39907940875436854 72325244718794 136305737150956066 182191475582114410))) (.seq (.seq (.w4 244676017018178082 138142935245456450 234789999806841374 226100639971220690) (.w4 19210669327058718 48486115637396490 248015750306008726 39899084571739618)) (.seq (.w4 213573959804060314 2744452013169170 138419264853970958 138142935245460538) (.seq (.w4 255510875078427171 268992323342635402 43419561940160422 775467315174414) (.w4 23855736568348690 242847043894575770 139683651795228102 142356555952492410))))) (.seq (.seq (.seq (.w4 222721299551424354 177966567791075602 212267904318377814 119701754494783466) (.w4 85922364862434226 112384302641777026 22556613199073286 181770036127668718)) (.seq (.w4 23293667359267910 67484211929481686 136308077950209822 142642128275702794) (.w4 182191475590631002 297872064710512402 127864223800037082 112383038901813790))) (.seq (.seq (.w4 6266977951223270 39622115049674914 163471697430125398 1337214676308762) (.w4 42855971855206234 70383776759970 9640825052266786 132364022267184486)) (.seq (.w4 83534242920468130 133212226891484150 197249600919379762 138560741065297962) (.seq (.w4 222721299551424090 244676266171371286 127582615837934658 261107910024564566) (.w4 242847005352331010 302554669887063594 0 0))))))))
def a20 : List (Nat × Nat) := [(753,2843685335226909692919392904834563845055316008),(883,3858376040594570611385637017438383758106812447),(156,85739262673086648422889471517294469134),(1348,85739262613663409662412109731168657422),(1480,4787143899000804784857768975245356),(135,7379431758557836861483),(1815,314468808283805502497940930567),(798,5192913425519699552096917055103016),(1090,495232539010429661390311915567),(2149,12755855459065298708088054157473908206415292451410276362838022)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138562042604493081 131528273373761374 302554631268009050 23434529125637181) (.w4 302519708870317446 67491225611076166 112384315564688342 129271796249860714)) (.seq (.w4 135746867561303902 133780073015745322 39199404171660842 158017230704283398) (.w4 64074172295744633 39201358595950430 182188902919245574 112383039895437854))) (.seq (.seq (.w4 38358432496291546 136305737208762130 153513631211395258 267614024217992001) (.w4 247635180877317866 138419539645760990 49333107890163354 197244262139236042)) (.seq (.w4 192181169984832778 26812074286847414 48488748458246146 19072715087482658) (.w4 133774412339939198 135742478125174314 138142935326461530 60870958954090763)))) (.seq (.seq (.seq (.w4 141093814081097770 248051251332061934 43278403437138502 83527714570961570) (.w4 247631675991066614 138419539739870586 112383039895439906 107741344240570074)) (.seq (.w4 237922155073576754 157981775732739738 182188894312927498 26819581865696042) (.w4 104603957542192638 92962267254033734 59747184915581746 130995778958855818))) (.seq (.seq (.w4 138419535445301405 60869829206513615 77902892194367171 85922364862434226) (.w4 84236877961824642 135745252580593314 138137738333200658 133210581913342227)) (.seq (.w4 135040491405777150 136165579505600162 244676017018178682 222721020376187970) (.seq (.w4 153724519325573394 297875036722760338 153795106029506266 249493995473148849) (.w4 53974697442215617 39619426417967106 39654846909845338 26817035036329665)))))) (.seq (.seq (.seq (.seq (.w4 67485208412096206 24426529275053362 182188692544492482 112383039975526794) (.w4 38358432496291546 297877691010191122 275922903650635606 2745486989656206)) (.seq (.w4 133214550464464230 249458394295373574 46796170533339138 177963299463827730) (.w4 67488309549797770 222721299551424154 133774412339942458 135742478125174314))) (.seq (.seq (.w4 153513631054373138 239326235827833813 83530570621062050 39055832111189758) (.w4 133773768088424014 114212614412373546 135891135341075242 106574643269013334)) (.seq (.w4 104786363737640934 69598447261158574 99434740131106218 162909670857184618) (.seq (.w4 71708299474570306 91272206258478750 135745110831075034 135885332931611822) (.w4 38358432547147606 13026143028093202 38634628963440094 129271611648970502))))) (.seq (.seq (.seq (.w4 136454085385197754 198476223138565974 255933250757397666 154324963262532506) (.w4 124625831345328142 182188825567235246 133208430048516906 94087140719794362)) (.seq (.w4 127582615837937426 275922903769386838 255932237122834314 135042329586765490) (.w4 259734966838690914 138560122655801714 153756661785498682 127582615665184542))) (.seq (.seq (.w4 129271525586049834 153475410146952546 154358056141527226 63685588293977889) (.w4 130397258073310910 106614675594220906 59044086053538118 31315270254527842)) (.seq (.w4 91275058084516114 127582615665184542 114212614412373594 38358432520408870) (.seq (.w4 182188894312931602 61579417932960035 492592078063114 51159672646082174) (.w4 174276577671447418 123218044237846578 143204768938265878 69737549406474230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104500769919539858 148552836467592066 124626990970767906 101402530966473902) (.w4 95214470834097218 127582615837937426 274653230839959382 138419479518447246)) (.seq (.w4 133774412339943738 135742478125174314 297877690932072026 217937319217303382) (.w4 117871406813875622 69596820576866282 103656344989407890 91272794625083714))) (.seq (.seq (.w4 129271276566809722 38358432483839446 110417650039458626 138138008961224470) (.w4 94089730556336787 69603159924477358 99293753417207794 4861114977555306)) (.seq (.w4 131801085445341206 101404730017651346 91272794671222794 129271276566809722) (.w4 136448480452873686 135883215613530378 297877690932073530 274688621476515670)))) (.seq (.seq (.seq (.w4 215085579568921 131238564785755938 59042612719846830 134197354913531234) (.w4 135043291780549234 39055857761455878 293234483351195214 197251971682730358)) (.seq (.w4 138560766979147018 91272794743839034 127582615665184542 114212614412373594) (.w4 38358432520408870 182188894312931602 138980220883535134 106049492134334098))) (.seq (.seq (.w4 213993311787749154 185847982984466150 151370888966243782 197243991555120342) (.w4 239332673974502666 246224258257716570 47644349376824626 222721295256716574)) (.seq (.w4 136169079945498750 244676017018178682 129276473479070786 154358056007044902) (.seq (.w4 103518472260488089 99152466169761282 46799310252218382 13166404958753954) (.w4 136166305531757834 129271276566809722 244676807294651862 51861895581860930)))))) (.seq (.seq (.seq (.seq (.w4 138562068236271618 138142935326459234 46796170564901659 222718877288435986) (.w4 244676205976817438 138137790025633554 72016063825614 244145528421814562)) (.seq (.w4 257765157496881325 13025087529747826 49086071020520314 113225867168648061) (.w4 63406333878668038 280983780640625826 49051037071903378 244113333427441414))) (.seq (.seq (.w4 222721303841674718 133774412339939874 114212614412373594 297878361047633702) (.w4 4298053358653206 214415434015899838 127583242625811966 71709909146502210)) (.seq (.w4 274651062065497742 239328121228690298 53974697442220826 136170316913246210) (.seq (.w4 244676017018178682 129276473479070786 122903722354610006 117871406829082738) (.w4 87331994603429586 144472368386083986 112381669876371474 124626990984924890))))) (.seq (.seq (.seq (.w4 101402530966473902 135885414686330642 99329698044253242 235109484099600957) (.w4 211817098838602 185843984373841922 177963299234316362 45393859404303110)) (.seq (.w4 239326287356829490 19075489636224866 68191472983281414 112383040040014114) (.w4 38358432496291546 297875036742946598 274053263688142426 297877690902053558))) (.seq (.seq (.w4 145452380227866454 146827416018030638 212418493223014 99296283073780866) (.w4 70572803427310 153756885025882482 182189023290662706 138562068136264222)) (.seq (.w4 135321283463545942 154320737020221378 133774412339943610 136446165566950954) (.seq (.w4 129276473479074058 143487810435518294 105486477839374158 87611764478379974) (.w4 105483410 0 0 0))))))))
def a21 : List (Nat × Nat) := [(2149,3345345921133651953900495739894412244815306758),(798,616566984871923566420725882920),(442,1272641050697634588737019437098),(1523,1621357445551595560),(432,931005867666333557035696324661),(1092,900809545403179032),(1772,1272641050697521998746805059631),(281,337581211934452931225500104407732627824680),(1090,7379431786047238217775),(1700,7379431803644525133901),(348,34349213789588619583227957518859421361526192463897),(1096,7379431786596994031663),(509,7379431803639424262191),(1947,4056885527267145500945457204158481),(705,10330573028833030774791),(333,7379431758557836861485),(804,8701787621740131174775821107167405)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 46940047723271017 39056192887655178 213995480722116298 124627755433791266) (.w4 222721479954206502 112383039917593658 38358432496291546 138137790025633554)) (.seq (.w4 85218883780645131 128285091908225922 142923268211675094 289851277749029463) (.w4 188520844405970270 144612113769501546 124627463445614554 74137331088266091))) (.seq (.seq (.w4 104078278263114082 121390969367105782 127725328933132126 149256858890212202) (.w4 220189991841763486 143767714617821782 93523666752311410 84656208547088498)) (.seq (.w4 113789946661898306 71426682759875506 69878299796113642 88878440528152506) (.w4 124629301641152982 144612113771596606 227225092458090502 133774412298129534)))) (.seq (.seq (.seq (.w4 114353154342587946 297872064710512370 101301367207563030 74100991415879745) (.w4 142640732435711994 110693291440574426 105345396753633254 88737703039797190)) (.seq (.w4 144330651685554634 91272794748030554 114353351903481562 135883215613529842) (.w4 101262128380187706 138142935326461474 290419751019121747 13160340410666530))) (.seq (.seq (.w4 290275285520685242 164736065975193442 94085143503899934 39763097262426590) (.w4 144471393468878414 205023349946912786 280985683365792849 101262682499386442)) (.seq (.w4 182188825674321442 127582615665184542 297875036635732778 101300022879522394) (.seq (.w4 142641565556869713 177126891988815838 103655589085254086 142501051493321074) (.w4 104359255011166754 69738640401043430 107739295556766170 128290954598615106)))))) (.seq (.seq (.seq (.seq (.w4 112383293389081170 93524478496018010 88877856418500554 69597297351921790) (.w4 83531592851327446 89018598207982394 135883215613531834 142787272361186362)) (.seq (.w4 101264688191049458 171215917536218966 103376519358382902 84797878042955238) (.w4 149964527805337926 142359257346675706 114351994707447822 120826606324484290))) (.seq (.seq (.w4 69598250746710082 70019423820909014 105346530620410338 128286625207486398) (.w4 112383293389081170 144752112536850010 204705389149751906 182188825502620458)) (.seq (.w4 133211118795165658 127582615685892926 128321620795789074 46093118952381921) (.w4 61293055227002890 138276010398779074 61398600869283710 192178902277359398)))) (.seq (.seq (.seq (.w4 136309688503436942 83390142431174342 130254416053865106 128283142168057886) (.w4 67488653012174498 144471380583583386 91272794743836690 127582615665184542)) (.seq (.w4 70442297734270554 93522764758845822 204705389149752606 38358432471781066) (.w4 297875036769685270 138138528607965146 94085610581626838 122940705286460250))) (.seq (.seq (.w4 136452298668444738 148130576783575650 85501629916056554 70160852827178962) (.w4 69737549406472134 88596961274431974 133211118852966874 153478339294202686)) (.seq (.w4 142782530723319766 182188825605246982 127582615665183266 297875036635732778) (.seq (.w4 85186049683033942 142639594158888466 184825657420222410 105346530682540022) (.w4 144330655980390970 97462645694828551 104504373396573874 88741237899595222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134759033600149438 91272408109748490 38358432496291546 133213592840900370) (.w4 98734792540524374 63406333878667598 222438669225762414 198799006017847670)) (.seq (.w4 222721415648445706 85641362364237782 204848875484811222 94650365472868826) (.w4 135885990077468406 244676017018178082 297875036727084098 6092964256091990))) (.seq (.seq (.w4 71302904742078 128848252470234878 85641362332388862 136164948193120214) (.w4 178951945022540922 144328422547330750 129272066841709186 127582615645523734)) (.seq (.w4 135745471525231402 297877690901926970 70339626590080854 122934279951292993) (.w4 177966683681652894 97464750228576370 104080004847700726 133214043547174862)))) (.seq (.seq (.seq (.w4 222721303852421130 104500198696095870 123500747448846446 204848875458465238) (.w4 94650365472868826 135885990077468406 244676017018178082 297875036727084098)) (.seq (.w4 198796394723348310 101406980421228051 142219396069922322 85641362364237782) (.w4 94649905980835774 142501060052061942 135742478125173282 127582748829098258))) (.seq (.seq (.w4 135320802509360935 97464870527635122 104221266327309050 70585470501981082) (.w4 142640058015092682 211885749854867410 142782328763128618 94650365472868826)) (.seq (.w4 297875036718829274 138137789891153654 48630374030480442 99014254167396130) (.seq (.w4 100420327644531450 128852783418902302 112383039895442114 244678589745663782) (.w4 88739343778907202 133773871181662142 153478343609093674 297877691059474010)))))) (.seq (.seq (.seq (.seq (.w4 132403012104556374 92256642890402353 134195843075737538 115479268916532294) (.w4 64109965459000806 100423810897084418 211885749927218766 142923276801610866)) (.seq (.w4 182188825595809626 88737587108054998 144328422544443762 134759033598577186) (.w4 136447054530023690 127582615665184542 129271525586049834 85115211870705850))) (.seq (.seq (.w4 290412208930881653 225114305137804554 249457200261301698 101262128294860254) (.w4 136447054476545738 69738039047032318 153478343570821126 133773768072695582)) (.seq (.w4 135742478125174314 129271611582386134 297877691018710874 49195810739031894) (.seq (.w4 38390412834180698 1060665917775789 172900993105985570 141097413193699418) (.w4 59322511403981654 357850275584922 7388720286334990 52285568210895002))))) (.seq (.seq (.seq (.w4 46795238548768198 13022386186426622 136735096641359382 138419539731877558) (.w4 128145625781571726 48204069423222646 1657881275996346 146304674617431493)) (.seq (.w4 129271611495612462 139826910468839610 245101505346506626 54541229257330362) (.w4 20901194240040754 351940485775818 46515155339247630 263960673638352462))) (.seq (.seq (.w4 132086588986295670 129271611584351950 135745832395673434 48629065111113606) (.w4 297877690934691170 280143954663804758 129271611585928526 46412402572990650)) (.seq (.w4 46377175236153129 48488301725157246 297877691020021634 128145625781571414) (.seq (.w4 136735066441420675 297877690952386430 128145625781571414 172901139134844779) (.w4 61577133200445530 4915 0 0))))))))
def a22 : List (Nat × Nat) := [(661,2746559798477174902171916097998338618247357762491944271912),(526,120900256599710839184916616),(1450,596749667340760483061650522248),(1456,2765620471217340404980574598646827148638535711),(660,8884304533352172332504905926901814),(435,41208644034969212478262177086042218513),(500,10952996417604697898426320567795752),(1025,19997189420188649824419),(964,13423108173),(272,62264365620048421171339311),(329,49268413108723056728334348),(992,58337349251934149740830797),(986,58337349251918206822105165),(1228,214757027592219442926049580458822669597088442594458437966113439750)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 42856375583576881 70375187087370 51863351498048970 144996458705519922) (.w4 70019080222347718 103515611796146110 282675271971965574 125191792035563018)) (.seq (.w4 45248487861067570 142782530723453714 222721299551424090 136588754086994194) (.w4 148270854677405510 160093317944938258 69737562292815950 84234545826433954))) (.seq (.seq (.w4 58623779293071910 290279146654471122 94788981444117770 129271611582254758) (.w4 148270987705913178 138142935326461714 61580732193343107 52143245878429334)) (.seq (.w4 147571410579555782 189927028373033066 132512039948324326 142498367021981538) (.w4 222721299551424474 136588754086994194 148270854677405510 189927522287587090)))) (.seq (.seq (.seq (.w4 45249995394584038 51868634400100006 266916740793434114 142501051442594154) (.w4 222721295248068570 136588754086994194 135745832386109254 6972512191154255)) (.seq (.w4 52143245878427798 13026371711862214 74805855827070486 136587392589434918) (.w4 138278810831757126 148271159770159290 6229295057669906 352004788655578))) (.seq (.seq (.w4 46796801917124614 145734066594586026 253118323801821222 138419539662669462) (.w4 129695081321696918 39764364392468226 11051769170038350 211469316199114)) (.seq (.w4 146585629648029334 142782629510713138 138419539731877854 127160557760221058) (.seq (.w4 148270854813319538 138142935326461714 135468652423975667 244674028360895982) (.w4 146860950088258758 52004531574347786 144752851172918590 222718580830834522)))))) (.seq (.seq (.seq (.seq (.w4 148271112376754450 247207207595118354 138419539646808070 135745832530018674) (.w4 47256827503122618 146860542069117477 196826537910409338 247212916637630662)) (.seq (.w4 353151600099478 52143241583329294 267191704386471374 13023425503364414) (.w4 138559938052034070 148271168211455578 54398949939547922 297877690935742314))) (.seq (.seq (.w4 145139407983284054 291681251497543610 135463696094399022 9649689976835658) (.w4 248333250325058990 10204878847023986 144752868445456162 297877691018710874)) (.seq (.w4 132508354757857110 138562042449170550 69597494960752419 9643380683247118) (.w4 135463957867465426 62421008165175298 169101802624588842 273809265531228266)))) (.seq (.seq (.seq (.w4 212418393474914 142502692003710754 131523411398168542 12738248211498506) (.w4 222721217956351670 203543554388861202 74663421755594278 69596820510149314)) (.seq (.w4 91836668026096190 196261320250425618 177966554997001894 63971736371662470) (.w4 10064313172562126 280982397739663506 266916740773252874 12738703578700446))) (.seq (.seq (.w4 54399048719470262 138560418957823950 143063881142308442 139685867886809206) (.w4 138142935326459258 282675288050339690 297877690901660018 131417772385832790)) (.seq (.w4 135463958025540785 33147610587270758 267620299359850130 138419539735941082) (.seq (.w4 49332503441903734 74584531998906 186443574689334722 244676296243352513) (.w4 142498392786011690 148276034409271258 99011762007543570 136730603969123318))))))) (.seq (.seq (.seq (.seq (.seq (.w4 33147610587270758 261005383890967410 70375304797622 139405101501580742) (.w4 138419539735941082 49332503441903734 138841748050352314 196090673724460694)) (.seq (.w4 186411280953443446 135745832395808106 49333108954300422 264977721988815034) (.w4 138557283745995281 137153481201520474 138562042459524918 281690254576684886))) (.seq (.seq (.w4 157274334522052394 141097426065497954 70375197580650 494163953124558) (.w4 54399297955893454 138560294393421238 128145625781571418 297877690935742338)) (.seq (.w4 126178413833326422 130397172315784486 65098301974978622 300548469123123006) (.w4 12175259538885642 501319586356010 129689851306643070 259879282246753314)))) (.seq (.seq (.seq (.w4 196119019576426590 267616794567443714 144752846970488186 297877691018710882) (.w4 148271309954813782 132055116533534482 2185479337874390 146302604184453178)) (.seq (.w4 138560199919865550 52002942322378251 266204965710135718 138140779165850606) (.w4 251604821480378422 115906059886464245 259874561945964134 130394985967459114))) (.seq (.seq (.w4 281690156782525422 83953960091193046 142219576460907478 148974997396852858) (.w4 222718576543469114 196119019444183314 148271013592895550 280990562432388882)) (.seq (.w4 286334184706443603 91412819180981470 55525017455500506 142219576623040050) (.seq (.w4 148411897258514618 196122236379271298 135745832390955070 73790822842961762) (.w4 500314416549382 138419539848273286 265960169752563766 55387668645351125)))))) (.seq (.seq (.seq (.seq (.w4 181062736823518754 98733075485232142 142359949039177402 297874839164489682) (.w4 98766675087396558 46093191794727765 264234636585930566 253540318332911634)) (.seq (.w4 132085145986860270 129271796394953042 45110821176545114 138142935326459254) (.w4 138560522086974678 54399181883379406 131246878798486966 142360000565543138))) (.seq (.seq (.w4 129693656544120794 133491249455734751 100143319465529026 197389616876293710) (.w4 142923276949065242 97465235558305338 69879854583320262 143063614991698958)) (.seq (.w4 132754547667439738 205273763675178582 287038018190640890 108581104807905478) (.seq (.w4 133071253143101370 48063890515106646 3174326577071402 49193737257683282) (.w4 133353226381493506 142923276799253942 138419539731877906 148411897258514618))))) (.seq (.seq (.seq (.w4 139721284198797282 266634385138195241 264095638511226490 144471444999311890) (.w4 49189412307537498 196121905810970810 138560582158061630 142223970158841078)) (.seq (.w4 108581104824422350 135745836694970298 261287283119460370 171777352412630654) (.w4 142362710515977754 148271305654603734 297877690931810066 138560522086977366))) (.seq (.seq (.w4 132616640546802378 3168288114283478 260716461562077518 54399053101993670) (.w4 146302604228101378 48206818295090894 69880378756241594 285770792360545294)) (.seq (.w4 144752649407631330 160057031983832402 130398525064941742 126320470890714318) (.seq (.w4 260724067955581262 148270889042776018 146302604228103834 297877690934693730) (.w4 71285807823523670 142360309802534842 129698316551653314 260755524184510434))))))))
def a23 : List (Nat × Nat) := [(44,1427412405490345838475807048060892202907262980),(421,10506605125125055745957532269125684),(933,58336684786296992615899167),(901,7121177359121713315917),(1882,221885373456517883584263271967248481517599),(1884,86077938153033948060448450042103324701),(386,7121177386057734537229),(1787,980892938179283492003842127082302170052753011518826741772),(2140,477894124721130291416669724702),(1889,299334536809317183229032673645999042931146579253633040),(992,7121258453605242888269),(1876,539800194219423316973825138718),(773,477894124721184344508742606878),(1852,22107364524766307872405295822536132841937666547724)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 260755283662937329 260720258163217189 264097219178995674 69879128716938606) (.w4 142359927549922318 131523548840529938 54399181883379406 69738404309403847)) (.seq (.w4 100280084068111518 148411626532966350 280985142259421154 244677919687609711) (.w4 54539854860584490 120967932364396182 126312001153732286 44967304950256214))) (.seq (.seq (.w4 259873191787692046 196119019389131606 146160346317522294 142501120162861110) (.w4 138419539731877850 148271159770159290 126178413708283666 130397172315784486)) (.seq (.w4 65098301974978622 300548469123123006 12175259538885642 130542758826679082) (.w4 48202845548904462 246087231726227046 43566801781464282 146160346317526470)))) (.seq (.seq (.seq (.w4 138560474792136654 148271309954813790 222721144849764114 47749654450479378) (.w4 146864222735894310 48203927651818438 138419535438351974 59041327394819890)) (.seq (.w4 125471643655933738 222722923132817054 148271481743941906 147707977737506954) (.w4 11894282744666879 8233978450084758 100278533628432130 48491483230867022))) (.seq (.seq (.w4 105064355540045614 90142694372742294 141515871887498026 142360279524116030) (.w4 134898388107595734 130538283331031158 133350108332888158 146160097444829370)) (.seq (.w4 281936684758798130 136731922523299666 263534836083396278 130676826198711030) (.seq (.w4 297877691101420238 496723843288918 58199459232286186 138278806644785158) (.w4 300835020813540179 132511812253583910 246083400566638154 141237781178548562)))))) (.seq (.seq (.seq (.seq (.w4 142359953191142622 297877691018710874 146159998507355990 136871470307020918) (.w4 199502297256402738 105062714822428686 114634195466127290 189934421251656894)) (.seq (.w4 142782530725547982 300870140718944374 283100259073855157 222724542403120942) (.w4 148271060830986514 39907652981034770 133353230668862430 24564144344701119))) (.seq (.seq (.w4 255227824013250230 39905879092567686 297877691018712030 131523325502099286) (.w4 280986572493229774 58203560750520511 252702194078518822 70020218487639654)) (.seq (.w4 55809851057966894 138278682117603394 131523325502099294 136871667873285498) (.w4 67769088604048946 55841814292797626 128708412661370633 150667566680310878)))) (.seq (.seq (.seq (.w4 12736809275170434 127724723266848102 227224619940251186 49332503441903734) (.w4 138142935326461646 90005525908492346 67203265373963827 48625190923337942)) (.seq (.w4 178672037648863022 49335424026218450 138142935326461646 135745832402882298) (.w4 36244499942313858 289008476094660822 142364355431698186 49332503527100434))) (.seq (.seq (.w4 138142935326461646 135745832402882298 2326070663122818 187110497272766083) (.w4 8233699504757686 132513165128041566 144752851388793194 135745832395673434)) (.seq (.w4 222721144849763994 136871667877749010 282393813260664898 222720964427055474) (.seq (.w4 135745832395415826 249599900556762971 39336379267875134 49332709602955214) (.w4 2326384345684154 135179571135421367 104075679816810498 7530561678278926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145174763015046502 135462892975360734 67487794195143606 2326341235186774) (.w4 244672190202847086 142362770635949618 222721144849764370 146159998511816978)) (.seq (.w4 280986658382876790 179516882496229294 48625908260477854 97887353533302714) (.w4 249602069597593622 134342550489203214 136729259520500070 131661988445756202))) (.seq (.seq (.w4 49332503450292174 138142935326461646 139686099826708218 146162682855890738) (.w4 69738807869736499 97886885348840470 137152855004353078 11337109532773914)) (.seq (.w4 135460212646674438 39336151665935814 268324141440110158 138278527369678810) (.w4 148271309954816314 133350275725201170 146160097444829370 168820077509316702)))) (.seq (.seq (.seq (.w4 180921973416729646 193168518591090398 85642144172417030 298858184749549726) (.w4 129271723251404358 138142935330656090 148834259908235406 148271404428758682)) (.seq (.w4 228878892122050322 136731020581209854 18514420870481250 132509797872631874) (.w4 268319910654181746 126876183868540466 141236870776685794 133350275729133686))) (.seq (.seq (.w4 146160097444829370 258714999304294194 225672620618612750 8233699299235602) (.w4 300835201201013854 134342563499281894 12737140104041430 131523402808233934)) (.seq (.w4 148271404431511246 138701053364342546 45254569392017270 297875109821878190) (.seq (.w4 195277436709216050 178672037534830262 249606437651677186 138560414662853726) (.w4 49332632302587738 139549794742636238 141231450624429942 278634132998396090)))))) (.seq (.seq (.seq (.seq (.w4 7530570418159885 136735109430316726 133352986004494522 135745832402882298) (.w4 172618653717204866 84239313409606762 118008691238830082 212727898438044254)) (.seq (.w4 289427750821627838 289007492625272862 125195176475823850 278593992112411926) (.w4 142782530723319758 131523548840529938 148271404431511246 139409057248251666))) (.seq (.seq (.w4 45254569436581758 297875109821878190 45248659561022727 138142935326461870) (.w4 39899823129137071 125190095694271454 126456990664299798 148271404571624714)) (.seq (.w4 222721144816078610 141230131970253074 39899909049720451 90846063991526354) (.seq (.w4 264664567326379566 274794118619668334 45392102875271002 297877691013988726) (.w4 285349245519466326 135745832402882478 178950467645906563 97886782299243630))))) (.seq (.seq (.seq (.w4 189929340314259210 13163304081362906 67206323374591918 138142935326465666) (.w4 264696173858328634 24423415373963481 97890999840738870 189929340314259210)) (.seq (.w4 2049079567388462 126454018679964022 222721432699342766 135745832395415826) (.w4 28186993252699854 28499811718729350 119415761206711918 69877178808077598))) (.seq (.seq (.w4 189929340257108950 67204210253827882 142782530723450526 297877691024609290) (.w4 131523729229549690 280985142260993862 120968005172921438 126317906734289886)) (.seq (.w4 133352998743515194 135745832402882298 67069617801236354 33847380982564046) (.seq (.w4 88173039451046846 142360069190648790 131523127928491990 135468407572861918) (.w4 7496963252097142 132508599581344106 2222068079460414 0))))))))
def a24 : List (Nat × Nat) := [(859,477901378903318360633077252112),(947,7121177386061090365470),(1038,7121177386061090381901),(311,314467601165964983620197408779),(2137,5152358509832599782291136333463568),(2006,3549825292920170002542961830928415),(1003,58336685146612452273799179),(1057,4888538608604773630415005796458507),(626,626891170850065789545288679820827051797765707589349601384034459582470),(15,812253146927377872454345256857664478270445215782032471130220632571915)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 222721432699338813 135745832395415826 290279644762673210 130678827548479406) (.w4 27377983495114551 185707739510935298 49332434728587062 139686074196236474)) (.seq (.w4 90005817966923570 120968005184069426 126317906734289886 146160110183850042) (.w4 137469411359002742 185570768626978485 135461033113361194 178956291429829998))) (.seq (.seq (.w4 141233924481163322 138142935326461794 133352783990034550 108728429743411258) (.w4 203163169473105510 136729216831004498 134341154885800926 74412509959126)) (.seq (.w4 299146106520142186 244680823025114758 138142935326461970 135745832399999098) (.w4 67804745462910618 59746222844219177 100700879237221286 130540984911727882)))) (.seq (.seq (.seq (.w4 259457142609217358 125189030555619082 131946848057757486 12737140243631798) (.w4 138278999815556646 133350275725201246 134901098376403130 139686099826708538)) (.seq (.w4 141237235854151750 146756084130975586 127017715782456809 152492382323673890) (.w4 43707711252139786 246224193734909510 241575905247429966 142783643124046958))) (.seq (.seq (.w4 148411901410873310 49332632302587874 138142935326461646 234824972665032762) (.w4 145772712721190830 132504734015101837 48486115848950742 145737571449900846)) (.seq (.w4 138142935326461450 146159998507355802 234824762202329206 67769088649269166) (.seq (.w4 67207946875342895 260301292870505410 129271740431401334 148271159770159290) (.w4 234824959768596242 260331237241065390 260302559700521005 69597871699363718)))))) (.seq (.seq (.seq (.seq (.w4 97885803061906318 67204210253827882 297877691024608926 39340262021336918) (.w4 133350838280457986 94403812948381754 174730859648982989 104359164837301530)) (.seq (.w4 145179551903582142 144752846954498782 63792117514834042 130394762589314426) (.w4 97605492159349774 283100993465816022 129271371018473262 297877691018710874))) (.seq (.seq (.w4 146582357002751642 128849399116143122 39762465813106442 90004503705227382) (.w4 133350838280590302 287424016579104598 286473466183223642 118295384598844318)) (.seq (.w4 77901058196048914 203156701257336950 148412021618969210 135463764714655386) (.w4 138135062610642014 133350838280457986 39797667466514490 97323291224511513)))) (.seq (.seq (.seq (.w4 132510540867897286 285345659468450306 135465293629955890 67769032722285678) (.w4 146160191875387434 297877691018841806 133388097222807382 80013654003747093)) (.seq (.w4 142219576520679206 135745673491189338 71285983905910306 79701165949652510) (.w4 185286837133844518 280568753751004898 97181368261743642 193586801183755154))) (.seq (.seq (.w4 142641788925970746 148276034401013706 80152295375572514 75930080568608698) (.w4 289428773041670438 144752649407631330 49187831917088727 297877691013205678)) (.seq (.w4 132262197315964758 266495610398513469 266037171000247670 778293220286202) (.seq (.w4 178534525562064634 13730037824949994 151507761070800966 236935545451908658) (.w4 142360322570917558 227224894875439118 45391909598597238 138142935326465842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 113648131105950130 88739416731618550 143068489578384574 130679175438209146) (.w4 4435196060142751 265648028833617350 138560156998766302 135745832395542106)) (.seq (.w4 13721980321858826 178564904138643642 196119423045410133 178529968643054926) (.w4 222721020378808390 135745832395415826 264236367652230099 49193737220063290))) (.seq (.seq (.w4 222721020378812478 135745832395415826 103943472120102971 132506881537546710) (.w4 116604988555853882 91274100379030034 113648294333581826 142219645194538626)) (.seq (.w4 148698246866079754 127301072003076214 75227372505861838 69598250733471974) (.w4 82404116634210334 143068489578384574 289466246675107962 196119375800769945)))) (.seq (.seq (.seq (.w4 285065507229335610 297877691018844970 285103109669850966 132226772300406165) (.w4 114916143047838162 108582535006591550 129698333896542138 253397862859479894)) (.seq (.w4 130397554435620954 146298120238339526 142219645194539062 138419539731877906) (.w4 135745832399999098 297877690932072090 88497395381374806 134337976604495661))) (.seq (.seq (.w4 97885906096818642 227224620006187042 148271159770159290 289470404342517522) (.w4 225257864278777529 46092981331893118 10063058982469654 48628682858502746)) (.seq (.w4 177968350210988635 237360940511599814 142498190873264518 148270889038843866) (.seq (.w4 297877690932072210 136692770815545174 99434061453139822 128705917135555322) (.w4 148271159770159290 128748317050998546 55948041454558137 136727949616029546)))))) (.seq (.seq (.seq (.seq (.w4 297877690932074810 134342632213122902 178921168303624310 248759379908042582) (.w4 138142935326459146 148271043545595978 66366398389260050 197244786101132154)) (.seq (.w4 138419535436911582 231133694151696658 80292917030229310 104500769887029178) (.w4 129271800562913230 14012005556653842 133912263673846650 104363331036320734))) (.seq (.seq (.w4 222721175132114406 128713132685861138 135745832536313610 282991974269394738) (.w4 69738928134756645 64107873834964090 178948912824516610 138419539723227150)) (.seq (.w4 67203630390513198 62421291873409210 285068140084924206 135745832399478578) (.seq (.w4 227361840050506943 72325376053946 69602146323209258 125470990721687342) (.w4 296047137291177598 144610477359305762 130676143185268754 127723340241374794))))) (.seq (.seq (.seq (.w4 222719126214347286 136728374883852562 280991095090648342 282956223003299794) (.w4 135745832536313610 184015672855662131 129691552157728770 108447123381225238)) (.seq (.w4 138278084974020542 222719126214351162 136728374883852562 285068140171564310) (.w4 289430778841472818 17349798617747574 17666641668407322 94650464329990606))) (.seq (.seq (.w4 157703796733709890 129693587932913034 204567464859471362 87471160169930838) (.w4 138278527365615582 90849946458459998 142783978122184034 282671672836558802)) (.seq (.w4 222725650350936182 51830478972068114 46800345264226306 128425820847148802) (.seq (.w4 148273878304100530 128713132599480082 138142935326458254 197244786353802131) (.w4 127721892926658210 104500782771931078 282671672943512466 127899094553136890))))))))
def a25 : List (Nat × Nat) := [(663,2832539046015783743953271853206476865987026998),(947,869284348884410445),(1893,154163578626825417406806968520509238866226739132088332),(14,6014210584560920010769),(2025,1080953529290039313),(2056,58337681401416617489850445),(1686,21103462024910774015942504378091536395),(345,3914908660343852237441572215693329),(914,477901982923344145407678046225),(129,1569419870949893128956201310839148006908893961120418766859),(1758,236863613622604875558907772648541242261521),(741,9107428368036495633312789522677837),(2010,3914975522709525425467679849431117),(815,32071154965958653457583276672101613627),(908,142240265729510085558733951467335258094165469637050382931311063056620193722685023945127414394049773314052)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 48486115643428401 282958516481363758 138560414662854970 45391909598599482) (.w4 285067998451538106 148275776708742730 136695214648135442 34974341911352598)) (.seq (.w4 135463760413001062 148271159625715666 289435219970428690 90147732273008203) (.seq (.w4 114916142975885666 71287100592429630 285769594067945906 300411683060522954) (.w4 3174326577071402 196121669440704366 146019608832966714 144612113914072650)))) (.seq (.seq (.w4 138560474794233802 148411905699810906 131523325502099426 138142935326459146) (.w4 135569795777634214 300687334065640726 300408272788856218 138978366623645710)) (.seq (.w4 49187814639865738 142782530726858814 135745832395673442 138142935326459146) (.seq (.w4 101122950104162214 207627436922703882 136587865016961950 51164294025906566) (.w4 4294076103334174 249461241821601634 48486115618131706 90849551406531550))))) (.seq (.seq (.seq (.w4 138278939686147350 222718460660879198 82124256763388178 135745832360283914) (.w4 138138301015987686 138560126901881658 204429827280707378 13722332682981046)) (.seq (.w4 255095749518098434 134334012114797050 135465293776619806 128848235142647862) (.seq (.w4 138564632230301706 138142935326461790 281021649481437302 147990492107054109) (.w4 247635180760275762 7679244784311982 42855971855206234 15129282146140822)))) (.seq (.seq (.w4 222721299551420834 178948259793674514 147289509297491798 248050504116408902) (.w4 46093140258265982 23328434864981186 235384284673414309 211825667146202)) (.seq (.w4 52991781092261902 253261347330131434 131523707745014018 179655619562636378) (.seq (.w4 147426661672361778 147286250614362182 252698032478130267 66498469741403026) (.w4 17807516506067034 280987878155817950 196121965789515470 135149159432917062)))))) (.seq (.seq (.seq (.seq (.w4 203720591760888806 23435993789567846 252697744492399530 196121673658340678) (.w4 192040475538164490 148271481751801742 244674913164791946 23292056524364358)) (.seq (.w4 178951936378077690 222721217942459378 146621853673787222 69598706042344773) (.seq (.w4 48204082529502654 56935948579311206 142219576464052326 297877691101417310) (.w4 148974997396852858 280987878155817950 239996586800254670 116743879220464834)))) (.seq (.seq (.w4 51723150933036702 48204082529509306 142219645194538598 297877691101417490) (.w4 143064194684358486 179655417671258230 131558509860298546 252561134527386025)) (.seq (.w4 252733568943198038 23715587643605625 131526696956657678 14425792408915582) (.seq (.w4 14708263759318562 236657553518431754 17804003094103666 179656865065275230) (.w4 222721217942462258 127195385881497430 53274162537759353 138419535329952974))))) (.seq (.seq (.seq (.w4 244815470376420003 134901321573140410 138844698682136686 269169614208042878) (.w4 494000926563158 142219576478991010 148271309954813794 53974409496036442)) (.seq (.w4 58061436161952294 138415863132520450 133354252909088602 297875109821878034) (.seq (.w4 152174057596329778 246228450125088638 23714281863584638 178956806949506906) (.w4 133357345286197078 119559688592789266 133917937344252294 499455434625366)))) (.seq (.seq (.w4 283097630504061706 53976853579367382 20478500781887006 244674913135297850) (.w4 23292056524364358 134338152569438714 133354252909088886 297875109821878034)) (.seq (.w4 138846763269332786 126878803690331146 34973882411716950 132505081938247758) (.seq (.w4 91410581660439946 20479076450114346 144612113666211842 138419539723227154) (.w4 17807151582484666 138139306009759466 135745377261917170 5107)))))))
def a26 : List (Nat × Nat) := [(1996,869284347944886349),(165,5731528373653270034776912695779780878498349070),(1041,262725073468031382294940970659014261284878),(1795,18279035100315782184021336254602100750),(168,87400270176592018795726272144802660366),(1276,3914930954146699545258102203310094)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 44 then (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb475a0e131a562a3852e0a5b1486267c4ce097e12f816d42a004c108740f1c1d6836b05a40a9c0f981c60322037400c8014 else 0x28a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a1413) else (if page < 3 then 0x29245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a1453 else (if page < 4 then 0x29a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a1493 else 0x2a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d3))) else (if page < 8 then (if page < 6 then 0x2aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a1513 else (if page < 7 then 0x2b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa1553 else 0x2ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca1593)) else (if page < 9 then 0x2c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d3 else (if page < 10 then 0x2ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a1613 else 0x2d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a1653)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a1693 else 0x2e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d3) else (if page < 14 then 0x2ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a1713 else (if page < 15 then 0x2f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa1753 else 0x2fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca1793))) else (if page < 19 then (if page < 17 then 0x30246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d3 else (if page < 18 then 0x30a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a1813 else 0x31246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a1853)) else (if page < 20 then 0x31a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a1893 else (if page < 21 then 0x32266448c889910321e6438c86990c32166428c849908320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d3 else 0x32a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a9914))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x3328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196032be6578cae995c32b66568cac995832ae6558caa9954 else 0x33a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb1995) else (if page < 25 then 0x3428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d5 else (if page < 26 then 0x34a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a15 else 0x35286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a55))) else (if page < 30 then (if page < 28 then 0x35a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a95 else (if page < 29 then 0x362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad5 else 0x36aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16)) else (if page < 31 then 0x372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b56 else (if page < 32 then 0x37aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96 else 0x382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd6)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x38aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16 else 0x392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c56) else (if page < 36 then 0x39aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96 else (if page < 37 then 0x3a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd6 else 0x3aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d16))) else (if page < 41 then (if page < 39 then 0x3b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d56 else (if page < 40 then 0x3bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d96 else 0x3c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd7)) else (if page < 42 then 0x3cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e17 else (if page < 43 then 0x3d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e57 else 0x3dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e97)))))) else (if page < 66 then (if page < 55 then (if page < 49 then (if page < 46 then (if page < 45 then 0x3e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed7 else 0x3eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f17) else (if page < 47 then 0x3f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f57 else (if page < 48 then 0x3fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f97 else 0x402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd7))) else (if page < 52 then (if page < 50 then 0x40ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017 else (if page < 51 then 0x412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c2057 else 0x41ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a09f413c827504e209b4134826504c2097)) else (if page < 53 then 0x422e845908aa11442268449088a110421e8439086a10c42168429084a108420e8419082a10442068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d8 else (if page < 54 then 0x42ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118 else 0x432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca158)))) else (if page < 60 then (if page < 57 then (if page < 56 then 0x43ae87590eaa1d443a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198 else 0x442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d8) else (if page < 58 then 0x44ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218 else (if page < 59 then 0x45308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca258 else 0x45b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d2299))) else (if page < 63 then (if page < 61 then 0x46328c6118ba316462a8c51189a31246228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da else (if page < 62 then 0x46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b else 0x47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b)) else (if page < 64 then 0x47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b else (if page < 65 then 0x4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db else 0x48b6916922ca45848ae915922aa45448a69149228a44f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b))))) else (if page < 77 then (if page < 71 then (if page < 68 then (if page < 67 then 0x4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa47448e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c else 0x49b6936926ca4d849ae935926aa4d449a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c) else (if page < 69 then 0x4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc else (if page < 70 then 0x4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c else 0x4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c))) else (if page < 74 then (if page < 72 then 0x4bba97712eda5da4bb297612eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b40967d2cf259d else (if page < 73 then 0x4c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ea4bd297a12f3a5e64bca97912f1a5e24bc297812efa5de else 0x4cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a620)) else (if page < 75 then 0x4d549aa535426a74d4a9a91351a6a14d409a7d34ea69c4d369a6934ba6944d269a3d347268d4d189a2d344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a660 else (if page < 76 then 0x4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af4d5c9ab535626ab else 0x4e549ca539427274e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6538c27174e2c9c5538a27134e249c45388270f4e1c9c35386270b4e149c2538427074e0c9c1538227034e049c0538026ff4dfc9bf537e26fb4df49be537c26f74dec9bd537a26f34de49bc537826ef4ddc9bb537626eb)))) else (if page < 83 then (if page < 80 then (if page < 78 then 0x4ed49da53b427674ecc9d953b227634ec49d853b0275f4ebc9d753ae275b4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272b else (if page < 79 then 0x4f549ea53d427a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2c9e553ca27934f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df53be277b4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b else 0x4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fbc9f753ee27db4fb49f653ec27d74fac9f553ea27d34fa49f453e827cf4f9c9f353e627cb4f949f253e427c74f8c9f153e227c34f849f053e027bf4f7c9ef53de27bb4f749ee53dc27b74f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab)) else (if page < 81 then 0x5054a0a54142827504ca09541228235044a085410281f503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f501ca035406280b5014a0254042807500ca01540228035004a00540027ff4ffc9ff53fe27fb4ff49fe53fc27f74fec9fd53fa27f34fe49fc53f827ef4fdc9fb53f627eb else (if page < 82 then 0x50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b else 0x5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c5136a26944ca898512ea25944aa8945126a249448a890511ea239446a88c5116a229444a888510ea219442a8845106a209440a88050fea1f943e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b))) else (if page < 86 then (if page < 84 then 0x51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d6a3a547428e751cca39547228e351c4a38547028de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce519aa331465a8c8518ea31946228c25182a2f545d28b7516aa2d1459a8b25162a2b9456a8ac else (if page < 85 then 0x5290a51d4a329455288a50d4a129415280a4fd49f293d5278a4e949ca938526ca4d549a29335264a4c5498292c5256a4a9494a928524ea499492a9225242a47d48f291d5238a46d48d29195230a45948aa9145226a449487a90e521aa431485a90a5212a421483a906520aa411481a9025202a40147fa8fe else 0x5318a6294c4a988530ca6154c229835304a6054c0297f52fca5f54be297b52f4a5e54bc297752eca5d14b9a97252e2a5c14b7a96e52daa5b14b5a96a52d2a5a14b3296552c8a58d4b1296152c0a57d4af295d52b8a56d4ad295952b0a55d4ab295552a8a54d4a9295152a0a53d4a7294d5298a52d4a52949)) else (if page < 87 then 0x64d0c0a572a2f666168afa192cafd35656b82975fb25764a8b5d98e3abf05ddac9958f12eab5a00a95167db13a5e9eba29802b15c5c96bc4566e2bed618cc3e1735b0e85550c1ad7cf3061620ac5217b1ae875ce2c7318343272533ea6714cda99a5332a6614cba9955328a64d4c929915320a63d4c7298d else (if page < 88 then 0x54a0bdb55e82fff5d94c8a57baaa906104bc8d6512f905c02c6bd5912f936250c0117f9ac896392c00555c2e6662c0bed9847322c5c94c25979bae725c98acfd8312b0b6268af1d69931ec6208ab1593732495866aaf9889ab1355ccc6398c3b057566ec92979caa6a641ea87d60eaa3259eeae7585aae51 else 0xbc05556b1085c2caaa98e8acea550cc26d8f72a1362d4b6e164e325e5678b5818b332616200ae1d8b0ad8a5b54aea9518ab4e562ab7257032bf95770b2657daafaf5826b2696632b61563cc3c55daaff8577ec4717edb173592aabc57c630b1548cadad89fae58)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10757 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10757)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 55, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5687) : wantedMask i=outRhs i := by
  by_cases he0_44 : i<2816
  · by_cases he0_22 : i<1408
    · by_cases he0_11 : i<704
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
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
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
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases he9_10 : i<640
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases he11_16 : i<1024
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
        · by_cases he16_19 : i<1216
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
    · by_cases he22_33 : i<2112
      · by_cases he22_27 : i<1728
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
        · by_cases he27_30 : i<1920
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
      · by_cases he33_38 : i<2432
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
        · by_cases he38_41 : i<2624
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
          · by_cases he41_42 : i<2688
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
  · by_cases he44_66 : i<4224
    · by_cases he44_55 : i<3520
      · by_cases he44_49 : i<3136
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
            · by_cases he47_48 : i<3072
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases he49_52 : i<3328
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
      · by_cases he55_60 : i<3840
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
            · by_cases he58_59 : i<3776
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
        · by_cases he60_63 : i<4032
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
    · by_cases he66_77 : i<4928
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
          · by_cases he74_75 : i<4800
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
      · by_cases he77_83 : i<5312
        · by_cases he77_80 : i<5120
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_81 : i<5184
            · have h := outPg80 ⟨i-5120,by omega⟩
              rw [show 5120+(i-5120)=i by omega] at h
              exact h
            · by_cases he81_82 : i<5248
              · have h := outPg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
        · by_cases he83_86 : i<5504
          · by_cases he83_84 : i<5376
            · have h := outPg83 ⟨i-5312,by omega⟩
              rw [show 5312+(i-5312)=i by omega] at h
              exact h
            · by_cases he84_85 : i<5440
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_87 : i<5568
            · have h := outPg86 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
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
