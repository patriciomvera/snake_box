import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4e813904e013704d413404c012e04b41250490122046c10c04281090420104040c0eb03a40e8039c0e603700d903540d203440cf03380cb03100b802bc0ac029c09502500930248091024008d022408601c407001bc06d01b0068019c064018c05f017805d006c01a00640180058014 else 0x7f01fb07e81f807dc1f307c81f107c01ed07ac1ea07901e2076c1d9075c1d6072c1ca07241c8071c1c607101c307081c006f81bd06dc1b106a01a706981a50660195064c191064018e063418c062c186060c18105b816c05ac164054414d052814505101430508141050013f04f413b) else (if page < 3 then 0xafc2be0ae02b60ad02b30ac82b10ac02af0ab82ad0aac2aa0aa02a70a982a50a902a30a8829f0a702920a4028d09c427009bc26e09ac2690994264098c262098025e096424d0910242090023b08e823908e023608c423008bc2240874211083820b081c205080c20208001ff07f81fd else 0xe5038a0e243880e1c3860de43760dd436e0da83690da03620d8035e0cf83340ca43270c943240c5c3160c503130c0c3020c043000bf82fd0bf02fa0be42f80bdc2f60bd02f10bb02e90b9c2e50b8c2e00b742d70b582d50b4c2d20b442ce0b342cc0b2c2ca0b242c80b1c2c60b142c4)) else (if page < 6 then (if page < 5 then 0x113844d113044b11244481118444110c44210e443610d042f10b442c10ac420107841c106c416103040b102840910203fc0fec3f80fdc3f60fd43f40fc83f10fa43d70f4c3cf0f383cc0f2c3ca0f243c70f183c40f0c3c10f003be0ee03b50ec83b10eb83ad0eb03ab0ea839e0e68399 else 0x1454513144850e143450c142c50a1424508141c5061414504140c4ec13a84e813984e413884d6132c4c913084c113004bf12f84bd12ec4ba12e44b812d44b312c84af12b84a2126c496125048e122c489122048311f847c11ec47a11e447811d847411cc46b11a045e1164451114044f) else (if page < 7 then 0x1858615183860d183060818005fd17e85f917dc5f517d05f317c85f117c05ef17b85ed17ac5ea17145c217005bf16ec5b516d05b316c85b116bc5ac16a45a3163c57a15e057715d857515b456b1534541150053e14f053a14e05231488521148051f147851d147051b1464518145c516 else 0x1c1c6ef1bb86ed1ba06de1b4c6cf1b306cb1b206c61af86b91ad86b51ad06b31ac86b11ac06ae1ab06aa1aa068319f067419c866e19b466b19a06671994663198865f197865d197065a1964657195865519506531948651193864d1930649192064318cc63118c062f18b862d18a061f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1e587951e507931e487911e4078f1e3878d1e2c78a1e247881e187851e107821e0477f1de47761dd075f1d787561d5474c1d287471d107431d0873f1cf47381cd07331cc872f1cb872c1ca47281c8c7201c7c71e1c7471c1c6c71a1c5c7151c507131c487111c4070f1c3870c1c28708 else 0x214884620d483420ac82a20a08272098825208c8222084820207c81e207481420188021ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47ef1fb87ed1fb07eb1f907e21f707db1f687d91f607d21f447d01f3c7ce1f307cb1f207c61f107c31ef07bb1ee07b51e9c7a01e70797) else (if page < 11 then 0x253493e24f493b24e092f24b892c24ac92a247891d247091b246891924609172458914244890324088fb23e88f923e08f723d88f323c08ed23a88e9236c8da23648d823588d5234c8d2233c8cd23308cb22f08bb22d88ad22b08ab22a48a8225c890223c88e223487121c086f218085f else 0x27809df27749dc276c9d727549d427409c9271c9c226f89bd26f09bb26e09b626d49ad26ac9aa26a49a5268099f267899d267099b2668998265c995264c987260897c25ec97a25e497825d497125b896c25a8968259c9662594964257495c256c95a256495725589552550950253c94e)) else (if page < 14 then (if page < 13 then 0x29c0a6f29b8a6d29b0a6b29a8a6929a0a64298ca622984a602970a4f2928a462914a432908a412900a3f28f4a3c28eca3a28e4a3828dca3628d4a3328c8a3128c0a2f28b8a2b28a4a222880a1e2874a18285ca122840a0f2838a0d2830a0a2824a08281ca0627b49ec27909e327889e1 else 0x3580d5e3574d573548d4d351cd4234f4d38344ccf633d4cf433c4cef33b8ce93390ce13378cd93350cab328cb222c84b202c74b1b2c68b132c38b092c0cafd2bd8af12b30ac32aeca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca8029fca7e29f4a7c29e4a7629d0a7329c8a71) else (if page < 15 then 0x3fc4fef3fb8fe93f40fcf3f2cfc93f20fc33ef8fa33e88f9f3e74f9c3e58f903e30f703dbcf6e3dacf693da0f613d6cf563d44f353cd0f333cc0f2e3cb4f283c8cf1e3c64f143be4ef83bc8ef13bb0ee73b7ceda3b54dcd3730dcb3720dc63714dbb36d8db136acda63684d653590d63 else (if page < 16 then 0x5119445510d442510143e50f543c50ed43a50e543850dd43550d143350c9431508d422508541f507541b50694195051411504140b50294034fc93f14fbd3ec4f793dd4f713db4f653d84281058415904f4139044410d04240fd03d40f103b40e1019406101740510124044ff63fd4ff4 else 0x540d50053f94fc53dd4f653d54f153a54e8539d4e553914e253554d253454ca53254a952a14a6528d49f527949b525d4965255494524d4925245490523d48e523548c522d48a5225488521d4855211483520947d51e947851dd46c51a9460516d45a51594555151453514544f512d44a))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x599d664598d6605979653593564b5929648591d64158bd62e58b1622587d61957fd5f657c95e757515cb57255c8571d5c657155bd564956f5599562556d559554954d5521547551954354e953954e15315491522547d51e547551a54615165455514544150f543950c5429509541d504 else 0x5e8578e5e357895ded7785dd97755dc97705db976a5da17665d917625d857605d7d75e5d697445d0d7415ce57375cc57285c8d7225c8571e5c757025c056fe5bf56f15bc16ec5ba16e55b796da5b616d55b4d6d15b356cc5b296c95b116b65ad56b35a6d6965a3968a59e967659c566a) else (if page < 20 then 0x64f193a64c592b64a1918645590b64058f763b58eb639d8e063258c462d98b562b58aa62898a16275898625188d61ed87861dd87361c186c618d8576155852613183d60c583060b58276095823605980e603180b60117ff5f997e15f797dd5f717cf5f357c65f057b85ed97b55ec97a5 else 0x6b69ad86b59ace6b19abf6af5abb6ae5ab66aa1a9e6a65a926a41a886a15a7f69f1a7b69d1a6e69b5a6a6991a566955a4b691da4468fda3068b1a2a68a5a1968099f467bd9eb67819d3673d9c4670d9b066bd9a9666d991663d98e663598c662198165f597c65a194d653194a6509941)) else (if page < 23 then (if page < 22 then 0x7261c967211c7071b1c687179c4c7115c447109c4070cdc307091c237081c1e7075c08701dc067011c026ff1bfa6fd1bea6fa1be56f89bdd6f71bd16f29bc96f1dbc66ee5bb86eb5ba86e99ba46e89ba16e79b946e09b7d6dbdb656d8db626d79b516d41b406cd1b2e6ca9b0e6c15ae7 else 0x75fdd7e75edd7875ddd7575d1d6f75b5d6b75a5d677575d577559d557551d537539d4d7525d457509d3e74f5d3974d5d3274c1d2f74b9d2c74a9d287495d237489d177445d107431d097421d077419d017401cff73d1cf373bdcdc7361cd07335cc57311cbc72edcba72c9cae727dc9c) else (if page < 24 then 0x7a49e8e7a2de8879f9e7b79e5e7779d1e7179b1e6b7995e64798de5f7979e5d7971e4b7909e3d78d1e3178c1e2c78a5e287899e257891e237885e1f7879e1d786de19785de167851e137819dfb77cddef77b1de67791ddf7779ddd773ddc77711dc276f9db7769dda47689d9e7675d83 else 0x7ee5fad7e8dfa27e7df917e05f807dfdf797de1f757dbdf6d7dadf6a7d9df617d6df5a7d65f497cedf397ce1f377cd9f2f7cb9f2b7c85f137c3df0e7c31f017c01efe7bd9ef47bc9ef17bbdeed7bb1ee87b9ded97b59ed57b35ecb7ae9eb97ad1eb27ab9ead7ab1eaa7aa1ea17a5de95))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x84ea13884ce12f84b20f283be0ed839e0d0832a0c482d60b482ce0b282c60a1827a098825e08b821e0868216083820a08181f607881de063817e05c814e052814604480e603680d603280be027809a024808e0178056010803e0017ff9ff17fc1fe67f8dfe27f5dfd47f45fc97ef5fbb else 0x8efe3be8ef63bc8eee3b88ea63a38e6a3968e323898e063778dd23718db235f8d623518d3e34d8d2e3458d123408cfe33c8cee33a8cda3298c8a3208c662e78b2a2b58a6e2978a3e260890a230888220887e61f687d61e987961e3878a1db868a1968652187860e172859a151853e145) else (if page < 28 then 0x94a651f9476518945e515944e512944650f942e508940a4fc93ba4eb934e4c192c64a4927e49e922248391e647591ca46c91ae467919a460917e4589152453914a4519122447911243590ca42e90a6413904a4038ffe3fc8fee3ec8fa23e78f923e38f663d88f563d08f263c88f1e3c4 else 0xa15283ba0d2828a062811a0428099fee7e79f7a7dd9e567899e1a7859e0677e9dd27289c967239c326ee9b2e6c79b126bc9ad66b39ab66ab9a9e6a29a7a6949a1668499ca665995e654994a64198be61b98225f897da5ba96de5b596ca5ac96a65a89622572954a550953a54494ea52a)) else (if page < 31 then (if page < 30 then 0xabf6afaabe2af6abc6af0abaeaddab4aaceab22aafaaa6a9faa6ea93aa42a8da992a51a6e69aaa64a93fa4f2924a48691ea466917a45a915a45290ba416904a40e8ffa3f68fca3ea8f9a3d68eba38e8d8a35e8d0a3368b2a2b68aba2aa8a9a2a2899a24687fa1ea872a1b2867a17a85d else 0xb23ac81b1eac71b1b6c6cb17ac53b142c4fb12ac47b0fec36b0aec19b062c16b046c0fb03ac0db022c03afeabf5afc2beeafa6be5af62bd7af56bd1af3ebceaf36bcbaf26bb9aed6bb4aecebb2ae8eba1ae72b9aae2ab7caddeb6cad3ab4dad12b42ad06b40ace2b2cac96b00abfeafe) else (if page < 32 then 0xbb6aed4bb4eecfbb1aec5bb0eec0bafaeadbaa6ea6ba92ea0b9d2e71b99ee65b97ae5db96ee48b89ee15b842e06b806dfdb7e2df5b79ade4b782dd6b752dceb6aedaab622d63b57ed5db572d4bb52ad46b4aad1db46ed1ab402cf4b3cecf0b3becdeb32acc8b31ecc6b30ecc2b25ec90 else (if page < 33 then 0xbdfef7ebdf6f7bbdeaf79bde2f77bdd6f74bdcaf71bdc2f6fbdbaf6dbdb2f6bbda2f67bd96f64bd86f60bd7af5dbd6ef5abd66f56bd56f54bd3ef4bbd2af49bd1ef45bd12f41bcfef3cbceef3abce2f36bccaf31bcbef2ebcaef28bc9ef26bc96f23bc8af18bc52ee8bb86edfbb72edb else 0xc04afffbf3afadbeaafa9bea2fa7be9afa5be92fa3be8afa1be76f9cbe6ef9abe66f98be5ef96be52f92be46f90be3ef8ebe2ef89be22f84be0ef82be06f80))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2148 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 36, refAt (2112+i.val)<12307 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2148) : refAt i<12307 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7253, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2148) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7253, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141517018758586165 131528333577226670 293230270268775054 138701023299445026) (.w4 149964935810325742 132759860535824242 170648136696668406 61859948077318674)) (.seq (.w4 259172742806179022 134617128001668934 302242692184217138 239187375388166574) (.w4 3026060291804478 294783304392050230 260579782706536246 149397162645851522))) (.seq (.seq (.w4 150101086282649766 138841765081845938 138138103410659186 299568851718709390) (.w4 24563752505942346 139123583652662782 24563752544472918 301952854757674338)) (.seq (.w4 152633338839369438 56365568158276806 281131501995229186 149960353082183614) (.w4 139545473998983314 298442895974141782 292813555161832686 299844768870372914)))) (.seq (.seq (.seq (.w4 121808869676720519 139263990442434950 301819496183041878 125722977678724330) (.w4 149821243395606274 89586904042507554 55946783083007034 289426853309253182)) (.seq (.w4 219264778832214 50599299748265986 3025952746439610 285492963937558754) (.w4 149960378828002606 138701023309533354 139545473999114098 299568851578589014))) (.seq (.seq (.w4 202776742853018370 118434116286880341 110129054022048578 56085605059856190) (.w4 274792512290756586 70375435607670 33567435140828866 296182136588537118)) (.seq (.w4 190778378019478206 149115945340047286 138701023309533330 139545473999114098) (.seq (.w4 298438304657248086 260576286750351682 243693641111019902 64537263178974942) (.w4 9366724641753730 202741390744027414 149256657058336502 296608472348954482)))))) (.seq (.seq (.seq (.seq (.w4 202775488759144738 228348574271610053 274235571072599618 149960353082183614) (.w4 138138099115036514 149117469994721570 296226443747462378 149964832790089509)) (.seq (.w4 301815759418101618 156855472158744706 299843879740443962 301955831195963534) (.w4 120542408402575751 152633338839369438 56365568158276806 281131501995229186))) (.seq (.seq (.w4 301955998673735614 149397162751497778 139123562190934182 138138103410659190) (.w4 260584567444283534 199961937089858794 141515867557928809 301992054950793382)) (.seq (.w4 68331097953994733 301252530289189042 138701023439296214 293230274418511078) (.w4 351944691613714 20482559571985566 118859365222121474 260579718427906106)))) (.seq (.seq (.seq (.w4 138138094820467070 9790108717912230 117731243893820634 136449107492540798) (.w4 3313518068310242 70164194251440138 273531729035595058 150382587022090090)) (.seq (.w4 260579920143388518 90286085996481770 61011932489779974 301955998628513334) (.w4 139263990580713010 282992481271222102 64528703306930521 273813216883707166))) (.seq (.seq (.w4 282957133549474870 69315212603493766 56085596411595310 199919833512216614) (.w4 149397428905511342 150382561259360422 139263990431944546 296613205401866106)) (.seq (.w4 199960738992038178 113507883439557497 223002147461204758 141515171880835198) (.seq (.w4 17385540275212462 234968918446374946 121817403835879070 139126959644282742) (.w4 99897582927679318 117308869205237797 62280176307605922 86628655049280718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 16396125966503670 3025952636469254 65519487907469658 278591565501368006) (.w4 141519904949739294 138560646597382286 139545473998720870 94646491483545838)) (.seq (.w4 298437862218210290 260584408383950214 299845795357331314 69459493278752575) (.w4 274368100820652678 228346675898286090 150241587547673902 139404715035267222))) (.seq (.seq (.w4 260575990399312162 138138094820461958 71392246835126414 70869200448456282) (.w4 298998510015023098 149115953921859202 251711886397214898 144898394967579158)) (.seq (.w4 125749244453523486 99861835871486218 293230274468712094 138138090525629678) (.w4 55948053319618726 136448592056224922 61860910238730030 9362880595823902)))) (.seq (.seq (.seq (.w4 141938178771455194 251711886382014270 131667090820497442 149256657058336134) (.w4 293230772628426610 299850326555173102 131064834570132718 139123583649256222)) (.seq (.w4 103414821981982550 234964945673850229 138138090535586682 260584666230235278) (.w4 149964570721028091 298442792750485362 287641392311639278 287606216741686849))) (.seq (.seq (.w4 71852653467865038 152637487751044222 93666650501220186 115476851056379614) (.w4 150101086282649766 139123240058556254 260584511606557926 70993664742962)) (.seq (.w4 212727712522038 294776376676393070 300967142492668082 146160097297374810) (.seq (.w4 274229888830873890 56368205268197706 56226789245787886 99857575422397154) (.w4 163189152035082418 116183042352156918 281123135180578030 139404740953968566)))))) (.seq (.seq (.seq (.seq (.w4 126003000771022678 1205427875807498 293230802703162430 281123135140076782) (.w4 139404740953968566 240704053780483926 55104720334291578 27660008187691750)) (.seq (.w4 121108343317532002 118996615252352062 299568692658245798 292100663766622590) (.w4 281123135166939470 139404740953968566 55527636320882518 255228214825784782))) (.seq (.seq (.w4 17526836082442858 299563985373826366 120832340258128658 149960009482576014) (.w4 121532076200202819 112663213693148066 301679754983575718 281123135156329710)) (.seq (.w4 138138099115823030 298442839918578734 279295399079222359 93242050110233466) (.seq (.w4 26111655489904514 164455481265032598 121108287524638058 301679754983575718) (.w4 11751784420547822 71818325328454 96759138645516086 294776376706403062))))) (.seq (.seq (.seq (.w4 256642573448579718 273386889975237918 146160470958215038 199920649620103458) (.w4 115759356833733719 149962964570020850 3033808404680562 298438162908905474)) (.seq (.w4 247526273285164926 279299565099750153 289715801448057366 125045544043352486) (.w4 138701023309142906 141660234440839026 281123135143477334 294776376706404218))) (.seq (.seq (.w4 141519913395100734 150382221948034650 168431916646731834 10210861910789601) (.w4 139263990431944870 222337999639220054 251711843445052081 199921847923579054)) (.seq (.w4 139550327444275202 274229888849481594 256643960536764342 249886236508527702) (.seq (.w4 279301098448948706 118574179439807642 138138094820462758 199926709822890222) (.w4 141519913373338910 247529889797049110 0 0))))))))
def a0 : List (Nat × Nat) := [(1851,11610939456),(2145,236958514208847),(1440,15053502505089021255697),(1420,1148514673748189319),(1999,77077655103591982862540935),(709,1148530066978087047),(734,93094151109865468454821934),(510,93094151109865468454821985),(1823,9408893416673310384263),(1807,586845542489771646204815171674),(1168,44580528202967964842924188348103774290757896347664),(1813,9408893416673310203920),(1579,1277606715198941765335794851857),(1196,631422266450044676753633288304),(1758,42374031005782620458325423784517828625)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 247527196803800149 93528545951811577 251716168494550146 139123583683730298) (.w4 281123135156329710 294776376711909242 274230601924418622 138138103535439798)) (.seq (.w4 141802127132266674 168435378298620694 131945241485058385 293230802703159986) (.w4 70461272169710 298438162740092726 256639025656172414 1200083812588630))) (.seq (.seq (.w4 34557330488492298 256642599095960086 139123240058556582 3031957243371662) (.w4 141514592082395138 138138099115827490 296046703478086783 1200024688073270)) (.seq (.w4 254813522926046426 149112423547475670 139123240058556562 299845679540801398) (.w4 20477397083692270 139404740937842690 294776376668917590 56226621668527410)))) (.seq (.seq (.seq (.w4 298441676170010330 141656600759046310 296044460499897110 151933800343209690) (.w4 149114901532573974 299850270714171538 70993848114414 138138099115826998)) (.seq (.w4 65381559202154254 256642663622444606 141516125263569186 199327257973166010) (.w4 163751222435579610 57076840721092162 116183042341670754 3031957243371850))) (.seq (.seq (.w4 139549798901547590 55945335740764026 257346342308749498 150100850060239138) (.w4 199608733095889686 131382364659457890 213015382273098454 138563846325469450)) (.seq (.w4 146019394168360806 70461272169710 55945335741947702 141519397981987002) (.seq (.w4 41869422252855462 146163713640568794 255266835144843554 57072515607367369) (.w4 172195858423157094 150522276494773526 251716447546841266 17381116344869202)))))) (.seq (.seq (.seq (.seq (.w4 149116765776583190 139123240058556562 146164933573676262 199925554621653322) (.w4 281123135156322390 16540870521982846 96759207507197958 100138350339229238)) (.seq (.w4 277887886657914610 149964901559770258 99857571004485802 86625807611499427) (.w4 163751767976119678 20486455091725910 100143718825920498 256639390838234250))) (.seq (.seq (.w4 199921298183490922 281123135148203246 139550327314254614 293231953895690106) (.w4 199394413043715954 278310932390677541 172201493313555862 141797342515502690)) (.seq (.w4 231165054904896426 120830965719173958 120546677559331718 11759532565009954) (.w4 98733449195102590 47507898181027762 281123135156323210 139550327314254614)))) (.seq (.seq (.seq (.w4 293230772628295546 181172122021991330 202458558812458138 68893450940907782) (.w4 231165055040423830 120546677559331654 121109700526020130 103801729628181410)) (.seq (.w4 47499029086014198 4715064508744586 294774671507916342 199920649749864558) (.w4 149960353082183818 138138103410659186 298438300362285198 121075526675145086))) (.seq (.seq (.w4 119277274321851014 70727616635262 139263990416219958 298438162786754702) (.w4 99892648000425854 10070412053911333 31317765658709346 22308586343700258)) (.seq (.w4 299845825407295830 281123135166943162 69317467310067638 122092784157919810) (.seq (.w4 55945460259162202 298438094041063610 27664058485902574 149960009482571122) (.w4 208546979875594382 55106408516750741 46521692076314914 139545538555740162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294776376711909242 122098878756097414 138138090669019302 120541940274073891) (.w4 270994816388238686 34278243599196410 119701930536668438 31886191676430118)) (.seq (.w4 141520123738522798 109707825092824958 55945460236225758 116464521597624506) (.w4 301678758447358274 122098878739186938 293231133462170390 154289835805970290))) (.seq (.seq (.w4 119700689290731398 281123135176511546 115901575955681206 294776376680187994) (.w4 299563298179452294 122098878739186938 293231133462170390 154360203476406130)) (.seq (.w4 112804805644062101 270153290596294498 115760164036871766 31315055491353954) (.w4 300264112233191202 120264893371846034 75227883371042598 299563289599873194)))) (.seq (.seq (.seq (.w4 116468224026943818 141520123738522506 75648515392212862 121817292032641782) (.w4 293230772628426610 199920649765982374 192746340525709095 259172742806179850)) (.seq (.w4 56369072851583746 274235498220293522 71990912618144118 116322194926536658) (.w4 149256657057814310 260584666231546094 11760795262061806 141520123738522506))) (.seq (.seq (.w4 55946499678080894 298438094041063610 149961894936645006 208541989010481294) (.w4 24700951976543669 122379249847831934 71144976019955290 150381637795777326)) (.seq (.w4 260584666231541818 47499875262074094 121816875368777146 139550327314255734) (.seq (.w4 199920649601748858 138138090669019302 200059123711510503 44825381951840230) (.w4 75227883453219602 118860662453640918 172196025787687026 71149163470586474)))))) (.seq (.seq (.seq (.seq (.w4 75646810253364622 20478277406491094 70375238729750 281132047468929386) (.w4 150101107750407558 139404732215660382 293230102612479870 299850361056858170)) (.seq (.w4 199921156536869246 64535992037051159 149256656999358810 9784788327534762) (.w4 163044691879201410 141520123738521686 199921156424011646 138705902525419362))) (.seq (.seq (.w4 138138090638609174 135145345652166822 123501194290864482 55946104430338378) (.w4 10211149463888058 281123135140074010 116464525909102518 298442792750880306)) (.seq (.w4 139126959464189798 208539944616136534 133349451020043137 27097221515648534) (.w4 299850360978478886 96757996073460094 251709296698263094 70461237821730)))) (.seq (.seq (.seq (.w4 139404740807827254 293230785569819886 260578507098366242 71147376779923314) (.w4 112803671851309003 133492374689488662 294776376711908838 163044691879198986)) (.seq (.w4 141520123738521686 199921156424011646 138705902525419362 138138090638609174) (.w4 109113102114820262 280000675586836830 172196446730652462 251711169229035302))) (.seq (.seq (.w4 109709847902093578 72075996496454 149960112694042810 139404727920299874) (.w4 298442792750485374 199921156536869246 267620714862185238 97750339914893030)) (.seq (.w4 55945481717615146 86627211957968934 299845808253505270 139263917569281274) (.seq (.w4 149962333058961266 66225602095259687 16397178083416026 260719802803355802) (.w4 24277811870368326 289611403583623966 0 0))))))))
def a1 : List (Nat × Nat) := [(1420,140199545118855),(709,140199343480848),(505,1148530617472098439),(1522,1148530617002336391),(2057,31708196544503851041919901673274026964864268923097539384411256150172458613453530398334981)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139545770491842349 299850326555304174 214276882637851414 149960009482702706) (.w4 286867023890160878 225397643995711538 70383791834262 139546474615865938)) (.seq (.w4 260584666230231098 214276882710599218 149960009482702706 9790380158785799) (.w4 3456076583079130 20899519168709610 149115945331917382 138701023309271186))) (.seq (.seq (.w4 298442895974141782 199921156536869194 243409322612722454 64533410544946382) (.w4 118861182007052094 35256001650300890 149115945340047286 139263990442561682)) (.seq (.w4 146164933429235582 118579286350569762 108440749557586695 298999338836493882) (.w4 9361012335249214 3030831827058966 209913522489065474 225395200112919218)))) (.seq (.seq (.seq (.w4 149256657006829606 138982506865299298 299850326695420046 21746989416385774) (.w4 139263990502330050 301678758561255254 31314741865390119 55811611946981346)) (.seq (.w4 47640625714495830 356007811809866 73684233444589582 3166698717775922) (.w4 190773683517588550 10204518244096346 132927221593742322 138560633713399754))) (.seq (.seq (.w4 139123248648752998 138138103410659190 301679948405477430 99859349097618670) (.w4 84091789630937035 136732811653481334 32306174969315954 496745300165374)) (.seq (.w4 3450321243668486 190773683443400794 10204518244096346 139123240058556582) (.seq (.w4 116183012277555062 299568851578462350 199921156536869246 26992952588569366) (.w4 155024312723905081 107738660034382254 65233735017764654 56085604964311074)))))) (.seq (.seq (.seq (.seq (.w4 3034229294301186 228352396795383070 149115953921859506 138560646598168722) (.w4 146164933430415206 199921156536869154 112810247432768278 136729036205267954)) (.seq (.w4 149960009482571638 144897831242405834 282252660098669378 262411603358195118) (.w4 141512620469067810 139545800425803950 299850326555304174 94086543775697238))) (.seq (.seq (.w4 99862003287657974 136727292657868014 149960009482571638 34553336293400383) (.w4 1201360337309266 139123240058556582 298442792750485366 199921156536869246)) (.seq (.w4 207834444561320726 143483757199561613 76710386016086 123782458649419582) (.w4 286896902632046858 149115541578254678 260584610393952118 26958910768614166)))) (.seq (.seq (.seq (.w4 84130410080702322 64534819342590257 271978729084625214 218637369639772538) (.w4 243409422480251582 73819473443229478 138701023308484750 296613205403176822)) (.seq (.w4 116468224023924794 251711886382011954 149960009482568446 134728312716730698) (.w4 243412283091650974 209212617959473618 240876229263164178 26958910657202518))) (.seq (.seq (.w4 139545469704016038 301679956995411798 99859349097618670 125467507571327743) (.w4 118861177911447010 139123596551590054 211610957455690 9362575813582958)) (.seq (.w4 281123135140074010 139404740807820030 293230785569819886 99857463627686178) (.seq (.w4 117873235390078190 93946029581598754 62565018434740446 284509957627119166) (.w4 150382561259358182 296607802334056286 92396100414937034 115765580033362622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251711886297727254 70461237821730 139545538319032118 138562158395330426) (.w4 99857480956321934 149960009482575086 109989333425299786 71989194793223998)) (.seq (.w4 214276375892658130 115756895791811202 301952283416662554 99854070606405430) (.w4 149397162664987886 138560612237512870 139545473998983014 298442895974141782))) (.seq (.seq (.w4 256464990472970570 65240950562954386 99893013082476470 91698821172108885) (.w4 149960378851986142 141797342542631082 54116379741160191 125471214203378938)) (.seq (.w4 149256682827222538 199925554469343090 292100663573417914 294776376666556066) (.w4 267898006540755234 60869928161972050 62981870783630590 296049194572122462)))) (.seq (.seq (.seq (.w4 139123562191720586 141799120761725250 141520123738522506 63547191632662398) (.w4 298442839918577350 141656867161704022 299843106834418462 124483968725714627)) (.seq (.w4 70159495633505734 214274713914383578 64530112057772438 149256657058336942) (.w4 296608472348823722 53134503097868618 141796067069329414 54399236734296354))) (.seq (.seq (.w4 139404727930788638 260584567304032086 172198150891607602 138138090535587594) (.w4 70480398537662846 267897883104317189 261287477286345502 214274567717723674)) (.seq (.w4 149959378073224994 301679948263526258 20481627626478830 141520123738522506) (.seq (.w4 294776376668917626 214840356696956122 244956482808253746 139550327318585674) (.w4 27938540239294294 260584666228000450 141520123738522182 63547191632662398)))))) (.seq (.seq (.seq (.seq (.w4 296085598880204342 124063894934462529 141520274338024886 139123596550672550) (.w4 141658383273365334 298442758262293990 150101116487802074 170477318563104714)) (.seq (.w4 244250965505807926 126456479546671898 167834220198568158 259875399548083458) (.w4 99860723466706542 10203766414711794 150244718591937754 150101081988468886))) (.seq (.seq (.w4 293230102613528434 301679956853592118 43708205118723634 260581423360312618) (.w4 141520123738521686 298438072582606718 122625013322551142 149959412414486746)) (.seq (.w4 146019359808753522 155558083964510498 54537368060364114 149963767683810258) (.seq (.w4 40603867235815282 195422916786193894 141520123738521686 298438072582606718) (.w4 260576312369549158 223846829131932030 118574106499946382 4435294724886794))))) (.seq (.seq (.seq (.w4 27944365152600694 139263990432075942 301679948263530638 212727616307334) (.w4 55946104474640494 3033808313589946 139545538555740162 138705902381371258)) (.seq (.w4 246896713737899862 149959927866397470 301674351913799538 261251499539635438) (.w4 65240976441412814 172799558831507002 52144461398479173 67625413325032650))) (.seq (.seq (.w4 149961066002979826 299850361052008306 53129640985826866 55945228509970438) (.w4 70461267976378 139404740807827254 138138077788966754 172799657833333530)) (.seq (.w4 149964433257334569 299850270723608718 298434666595944254 246890803884662386) (.seq (.w4 281123135156327214 139404740953968566 175571242023620438 139260597329401742) (.w4 157947863748251514 170929813642085122 140480702 0))))))))
def a2 : List (Nat × Nat) := [(1420,17114177671),(709,15311824489863958880280),(191,297981409550415),(1522,306288195469193167481872523956408421679128),(500,11364032117903432147070),(1740,7563953295272521891857),(1856,22016344093135180504001320998153626797302631055377),(1754,93094151078330372908367912),(480,579417902844364191460907606110),(1227,22016310622959078121702994943712183606434997731345),(1214,2341916615904322968510179747508234522013183825634344009733),(1071,19090706542849659174381725677132525444535689171506300046862118528893932464752048323006971502124928600013965312005)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144188316432535741 251710962903093254 66218888881444170 67629635334637142) (.w4 119137404296563498 72136331780492514 149960353106694506 150382587029295246)) (.seq (.w4 296608506708561758 141799120799993914 212727620502582 55946499632603246) (.w4 774792778686650 56085879922565482 3031819670061822 139545538555740162))) (.seq (.seq (.w4 138138077640068986 292812296672444498 301961431922314478 100561931613610274) (.w4 149959996533706334 20483405664948082 139545538555740162 55945335740764026)) (.seq (.w4 100593861689155770 170934417848730741 34415283170117134 293230802703162354) (.w4 40603923070394750 195422916786193894 281123135140076782 138560311580889014)))) (.seq (.seq (.seq (.w4 170965079619215650 135043785662861001 274094189322373066 139123587961524398) (.w4 281123135156330878 138138099115823030 18797450556540914 244957152840588526)) (.seq (.w4 202072956665536842 202030552260216621 57072120441407322 296608811660545234) (.w4 2885941049755454 292812296672707086 301961431922314478 100594183643144482))) (.seq (.seq (.w4 90854022452158209 125471317190582338 199926653981888350 6271732436633062) (.w4 260581423532277782 139409061413191766 257342103211937634 284502205092139174)) (.seq (.w4 150382221948030902 94508068956872994 53838563128746314 161891820547018618) (.seq (.w4 135323143180192558 246227780038500418 139123248648753318 146024195920433014) (.w4 281123135323447678 71569267123752886 44974151166658102 298442758262293990)))))) (.seq (.seq (.seq (.seq (.w4 170895437797727470 118157803901492482 3031819701786222 18788542871441250) (.w4 100564471012986122 301961431802650754 20485256915780110 298438162908905474)) (.seq (.w4 202068064546393982 294498410864647793 160484909667913654 132649203921915042) (.w4 52152106440265478 279301059916662286 149959399732610302 139123248648753330))) (.seq (.seq (.w4 301675262594453366 281123135323446510 138138099115823030 109713786377799142) (.w4 160555397594023478 259876919789293309 143350119258463826 100564471138160614)) (.seq (.w4 18797390437879050 244957152570573326 150101107758536114 146019389873000290) (.w4 301956604393627978 70993668145238 139550327314259766 244992332773658490)))) (.seq (.seq (.seq (.w4 19074626355534689 53839530586868974 192888242060989174 168680560657375178) (.w4 216384741027024754 139545474005536822 147424118078538426 122231971252602370)) (.seq (.w4 251712672511101502 241297956404789510 116183351588886534 299564204423848174) (.w4 31877627381747642 281123135180571822 53132656149204918 61011524687691782))) (.seq (.seq (.w4 116328641878361654 260581560805032730 138138090508198270 19253327196262566) (.w4 120824793778427681 116462524393000334 120542245152563330 71341835493706)) (.seq (.w4 139550327314259766 244957337277501306 149960009482573362 19255058037678222) (.seq (.w4 120826666414313793 261985083134250382 299850154677963158 281123135166947718) (.w4 71569267123752886 56085880101471798 122512836442260222 138138090582121266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 301678758694686886 286338100778205730 273391081649806122 141802170222055602) (.w4 27945305643353574 122518587178683602 83954372263482930 261986543438073206)) (.seq (.w4 141520123738522182 260579713984962850 139123583799992702 155480326751719254) (.w4 39196749914775917 100139990946090382 121247908310879538 57077046722892574))) (.seq (.seq (.w4 149963269347279394 260584666225381234 281123135156327986 138138099115823030) (.w4 298442839918577650 282679287928621043 221313409254622938 273243575530363042)) (.seq (.w4 141801362585227438 150386688842860094 94226323418714038 146162438152064406) (.w4 146024350457073534 71568708690320622 298440524915609466 139127955989794202)))) (.seq (.seq (.seq (.w4 187928358981668694 247349866099056514 54396690765909390 94232375007708686) (.w4 244252967023872350 218923719658898522 141797479977521330 294776376711908230)) (.seq (.w4 199921341020046106 149960039530566278 11759532682708978 298438162908905474) (.w4 138143051212984190 204984965715102495 38773854607974766 120408143326289866))) (.seq (.seq (.w4 115764051034315762 296607802464082946 141661424003649590 281123135166939898) (.w4 212727712518014 55945090854625390 27938133155324090 122513369021226222)) (.seq (.w4 139122703336543794 293228741118857046 274229854640342750 100174226019781938) (.seq (.w4 83953620668583285 139123583620155714 20485256968609934 298438162908905474) (.w4 100174122977136510 279297675412573905 70442267601339658 149958338689304914)))))) (.seq (.seq (.seq (.seq (.w4 53129027052834674 195416186844282886 70461328657182 139404740807827254) (.w4 138138077788966754 273384854169487683 128567760908914386 241160328723896138)) (.seq (.w4 45388370424173190 150101107684215674 141797479971098802 16537013786052150) (.w4 71573927033505254 138556149720880562 172193143893069670 141520123738522182))) (.seq (.seq (.w4 138138099115827490 254772189281066222 36810092509466694 118859365222383626) (.w4 177971064610430546 154185600103944502 149960378980310986 296608502423031950)) (.seq (.w4 53129559479755082 55945091071016966 57072575609512122 70461179237810) (.w4 138701023301279542 260576286552426818 199926744155752434 56086558712728826)))) (.seq (.seq (.seq (.w4 146160337887101694 138138103410663714 147705366508243383 146160110133776462) (.w4 281123135140076782 139404740953968566 124449794567376726 251709296511229422)) (.seq (.w4 87472388648411474 293230802703157202 70461272169710 139404740807827254) (.w4 294776376668917590 70477353229820194 251712530621600477 132367741923041618))) (.seq (.seq (.w4 299850167634956454 70461272169710 139404740807827254 294776376668917590) (.w4 57072575615410466 87505683093719838 17381116361376201 169944144411301538)) (.seq (.w4 141513565410893558 138138090524840102 211611170442470 294776376668921966) (.seq (.w4 298443028845756798 100136464681601010 87469201629448514 170892646221290734) (.w4 27938541304086818 149959317956528566 100179113727954802 0))))))))
def a3 : List (Nat × Nat) := [(1214,4543767358925104072100745998204945),(1984,945824578020984760567035576325),(508,112711687315591),(711,923333041903951937)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132050005485624557 118854271547675150 116464779386095050 152774570261152806) (.w4 190776960626790062 240316045318361622 118571645543324234 139263990442561702)) (.seq (.w4 40608866664647910 103802811866875366 56087022562772534 27939447374414590) (.w4 3033808313590142 139545538555740162 138705902381371258 19780194003160918))) (.seq (.seq (.w4 254528697669715306 132082813618423298 204567890086270438 205692501541195330) (.w4 138274868203954218 293230102613004130 3029423248969786 71861284569994)) (.seq (.w4 139404740807827254 292100663544054074 19641875486673798 71574120587132950) (.w4 251718204428583706 149960009482574410 161223501217828071 83530772475350190)))) (.seq (.seq (.seq (.w4 214276569202626046 9789778913067990 300124079047249114 116182612731953186) (.w4 149961757625228274 293230802692673378 141520123738521686 53132617494368126)) (.seq (.w4 55946104683298822 100136907233632442 236835215035007770 208367445721290149) (.w4 122231189433550338 9221980074871358 146160436608568538 59744350179233722))) (.seq (.seq (.w4 27945387299636934 121109700506750306 71569589245909578 70727616635022) (.w4 139550327314259766 118575549730721658 192887189777585955 27940641359076418)) (.seq (.w4 39201852526861379 52566094204671875 204984905794650478 211746232281536726) (.seq (.w4 139404732215660382 27940851898060670 283802893020529930 54398773837105966) (.w4 254527477881707446 146024195922663202 53129374670460466 55946319431663622)))))) (.seq (.seq (.seq (.seq (.w4 45390895976095930 71568708803431786 281123135148203246 139404740953968566) (.w4 139127956024140158 160763755986358102 93523791304133538 254386718951152498)) (.seq (.w4 216385479835590226 287457503426448790 251709292179561190 121108287411525410) (.w4 149960378746214986 139123248648752998 146160337958670198 141658383273369982))) (.seq (.seq (.w4 141520123738521790 53132617494368126 55946499820290054 100136907233632442) (.w4 126452919182072395 100141949361393330 281123135140071410 139404727930785718)) (.seq (.w4 298442792750485374 128952908956376302 166847464405800170 12034766892375106) (.w4 136446607727068054 211121265254006 136730067004489730 3448169506475314)))) (.seq (.seq (.seq (.w4 243975078233702490 300124079288819634 141518715005370402 138701023309271214) (.w4 146024195942190970 199921779090465058 121808581894414718 138138094820460530)) (.seq (.w4 17424216455585934 134763311363330569 108869383180197578 100417909538359326) (.w4 73820985458630274 118859524144172078 120267895463543898 262411607801136694))) (.seq (.seq (.w4 36522639070664810 150101116340339690 146019402758557874 27945542144299066) (.w4 301678758607785778 139123257125572254 220080431546175318 162342924155815925)) (.seq (.w4 25547966691483778 17385098033038010 289712056294640878 9365758157062230) (.seq (.w4 298441796462513542 139261928847511398 17420479823941798 35545082770037133) (.w4 214978177812464894 168681389544773710 136729534412560294 296608515298758494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 6691131825393718 205692003331151282 9365758157062230 121812529139752174) (.w4 139264321144823950 279258892837916502 218917182505944562 53832886189889446)) (.seq (.w4 70461267968494 138701023178201198 298438300216004474 136868060249656710) (.w4 149960039603963890 301678758550245238 110271006909569135 136588603856461206))) (.seq (.seq (.w4 192884784622013786 216389143511638082 294636996603743990 116464289676070694) (.w4 228354574502926038 146160140256219274 118859524214563146 136727545826574918)) (.seq (.w4 35536226596757250 3454032307749658 139407042811723790 138565005963628598) (.w4 136873888289066854 139267697137489458 149957977962123122 300266160922991899)))) (.seq (.seq (.seq (.w4 176698921035303638 253683491206402346 252695820397249390 42432724533054810) (.w4 9785032867122394 262123883681352306 353469626126126 195423208869790706)) (.seq (.w4 214977602237431906 293230274418511738 218918535507939170 260584567354232626) (.w4 139123257314315766 97641208900816726 234822472910440249 61718961469988862))) (.seq (.seq (.w4 47924772075147050 97603039701442626 10211149542399826 279297718446001370) (.w4 351948997203378 44966716336832526 149118049934314802 139404715035267218)) (.seq (.w4 299850326555173102 136868060249656710 125758152350570034 138138090525628526) (.seq (.w4 221282516656654322 134762748760884154 139545473976829658 27945542002479158) (.w4 220046900877794542 298441843470568734 139125108306939698 97640848186609830)))))) (.seq (.seq (.seq (.seq (.w4 2746629439426205 59604806694278198 136446835610160382 113929928327628458) (.w4 61152558332578990 279436256719215658 119981283799403222 149115928160178314)) (.seq (.w4 299850361055154322 251715713221987578 9790380213993762 37936752598387930) (.w4 219902327705508634 199921779090460726 121816248306180478 293230806988031986))) (.seq (.seq (.w4 138701023447421094 219344908684332886 138420184080515774 5844211521752954) (.w4 27944914850611206 21744725811827123 188666980546151131 25688648299644566)) (.seq (.w4 56508440332799266 55947581965666466 202740751040585302 274376342862890698) (.w4 204993001680339898 51587739193904942 70461115663686 138701023301277802)))) (.seq (.seq (.seq (.w4 146024195942190970 116891634785914938 220046900877787930 199921779342378074) (.w4 150245268305943982 10211149457460442 121816248312597950 139121191359815822)) (.seq (.w4 109810514549477206 176701360591408182 84374995690916646 54115207224823598) (.w4 123778709167348750 115756895566502898 293230274525208906 220046900783025970))) (.seq (.seq (.w4 267335074770915190 71569589360463134 22174431894409390 289435043611353142) (.w4 109707601676797654 94086075590839362 251713170545903966 252695824692217338)) (.seq (.w4 146019724883070298 301679956995412026 125755046974004462 138138090525628526) (.seq (.w4 149963793329233326 116917756637939698 274795488734421221 56367071388174270) (.w4 148973996633164858 64983214 0 0))))))))
def a4 : List (Nat × Nat) := [(1504,34896518642846305854653257477616202043370472972293),(508,13758734471),(1563,11610939421),(1862,11610939482),(1132,10491908216294799902806831059715210984726119293540980968926667860424753157),(182,6490846480833858328143306984693808),(20,11610939425),(830,11610939521),(495,5675867723447482254117337120044091611608891432)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118153710785988541 131665742293048602 138564898596135250 70461277540134) (.w4 27940847575963754 260584666138480434 121812529139744850 139264321144823950)) (.seq (.w4 276867953263710038 294635647984012310 109007938677972610 239046234021761126) (.w4 100425352898744854 299845808240920926 267332055484272118 40607350512225566))) (.seq (.seq (.w4 300126712037313774 136449223625608786 219902327705507542 136868060112555258) (.w4 2893070924191282 293230274411700514 138138094830554994 194677260062492658)) (.seq (.w4 117032220779054034 172193070893308690 56092824853745398 289993222111568054) (.w4 69741367801743194 289711673987501650 20478543831441746 116889194965565526)))) (.seq (.seq (.seq (.w4 262127177723347026 136868060181499382 260581560757587334 298438300365300094) (.w4 149960378851991694 139263990431944546 18091812346892118 139547479819198755)) (.seq (.w4 119558886672343371 44974000617358906 117449005577080114 167552431649656542) (.w4 212083387078026 240458818680456282 149256665648533430 293235290934153062))) (.seq (.seq (.w4 139122625923583246 150101107798511674 301709656544972662 56226419800480493) (.w4 141519917835945530 116464504444358830 286190238895901218 121811914855882894)) (.seq (.w4 149960009482702706 57493061662842095 69456074416916030 136447780355247974) (.seq (.w4 187260177087660550 139263990416215338 262516702369222486 52426765368236362) (.w4 48206174029028114 497703007360934 41730909418094610 56507297761789094)))))) (.seq (.seq (.seq (.seq (.w4 118854615153711066 97884677900016366 131664153186734222 121808852496878114) (.w4 116469379278378026 301671345428172938 139406737947696674 150102426309693494)) (.seq (.w4 25967709556510582 139122625923588038 149401792593203030 223142915148258067) (.w4 57354364176762422 58202353873651562 181629169805624966 136448931383023154))) (.seq (.seq (.w4 301674360392057334 120121089327177250 149115928152051850 146019402758557542) (.w4 25975174193156154 293235290944116082 139263990413202634 136419018064203606)) (.seq (.w4 43424380903953918 224408921016700210 125752834991003846 67204188705459646) (.w4 148972407618996094 298437561480843406 286194263333077730 136870826109902990)))) (.seq (.seq (.seq (.w4 139264321144824190 57811095230025558 72129403854587169 18225975150313494) (.w4 136452418852034150 149394607083031074 25975174193156238 293235290944116082)) (.seq (.w4 139263762779935946 73117701616897906 219627101951269099 79566461142466) (.w4 263249834893841898 136445001638675670 74100566368390738 139545473998589166))) (.seq (.seq (.w4 121811957767277838 150102426197762338 118577048666447814 149960009482702706) (.w4 214839403329787371 77706734275870 150241587654099462 150102426309693310)) (.seq (.w4 286190475103768438 138138090506360010 171737917252112550 104499790810648610) (.seq (.w4 242562867266783274 98168562193467938 56086876312898358 149396862014920938) (.w4 298437561480843406 286194263333077730 136870826109902990 139264321144824190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94651807627054934 127440581254645466 28081293170249206 263255289611882206) (.w4 134763483232539290 232569217275854850 139545770405992386 298437561463410746)) (.seq (.w4 286194263333077730 136870826109902990 139264321144824190 289149255597526870) (.w4 75087386519081606 118155025175873142 77706706748590 148977161937690750))) (.seq (.seq (.w4 136871667887968430 54821420092170622 197386009025120802 193162995467095430) (.w4 187260177087664298 138138094820461866 145316697933320358 73538526746188990)) (.seq (.w4 100986550326199878 57774450605491810 292667625071642698 197386009025120802) (.w4 298437561632624434 193166435596832918 286190475121725610 138138090506360010)))) (.seq (.seq (.seq (.w4 58168974672072870 148974142644887570 87188842388754574 9785144812046978) (.w4 74245048912511226 139264299679289510 138138090506360010 117874378057682138)) (.seq (.w4 149115086451441698 131667610507087066 42297518827315326 211469268354582) (.w4 138701049075408918 31039954244010862 136871788188074722 139268951101998586))) (.seq (.seq (.w4 139122625923588038 292707740111015766 154609062412752361 211469196662138) (.w4 31039954403134750 138700464874783598 150102426309693306 187259962096947062)) (.seq (.w4 149960009482571050 119284227751354510 117445573883757423 131663023537463350) (.seq (.w4 274369977925437134 56507808876535330 58618961471276602 58198415380776594) (.w4 150241587547674090 301674339039121558 118151906867741550 187259962096949938)))))) (.seq (.seq (.seq (.seq (.w4 193171151461616938 138138094830686374 97043435542185611 61293038099433014) (.w4 136589509979218246 15552456870920322 251995564738023134 74663529060175442)) (.seq (.w4 211469187090058 141518882762067230 139404723625332578 193166663200739198) (.w4 286190475121725610 138138090506360010 301674339173339302 30929848381148478))) (.seq (.seq (.w4 181771316071829213 143768586452406066 145315084066426866 280281673874084514) (.w4 73538526767685862 56507808876661238 59181902762280506 131663856863479430)) (.seq (.w4 16959406551402102 115055682045545710 149115928152051850 139122625923588038) (.w4 150101107798515854 301674339028897654 94647929116527934 1200286837574062)))) (.seq (.seq (.seq (.w4 53134365643571278 298996890657947986 123782218153656326 125756284066270758) (.w4 18085035698232622 149112311771241510 139404715035267218 150102426309693494)) (.seq (.w4 187259962096947062 149960009482571050 301715197031948430 11617248752899769) (.w4 301396304396882502 117875048942734930 163193997646302598 214837483346527670))) (.seq (.seq (.w4 213997602413150546 58758234286792738 51861766607142918 14849516585420110) (.w4 98164413173924278 243266077931537950 25975272991038490 138841765081845074)) (.seq (.w4 286193941160464238 293230802673931466 150101107798511674 242535084273110902) (.seq (.w4 138138077565617758 290243288917811342 72271812101740550 299844803104541922) (.w4 73996000362914 91552719299485310 98206984928167962 0))))))))
def a5 : List (Nat × Nat) := [(1383,7139717694815128857709773278412817),(2083,1417351),(2120,23878683284359227243634693),(2130,262474118150771315337469468677),(1851,70730462464185854031437840),(1402,633898146196763196811954495623),(2143,123708749439101),(1723,163213287619668992375005319),(697,9019458653215419206818557778791541879063741298567911567582741178114441966966502022283344701514224246725997068293)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149115928160176869 139404723625332914 131664380815937406 136445551382695198) (.w4 118577048666447814 150101107798511474 290520357279567734 193166448470328410)) (.seq (.w4 138138094830686374 99012415930401363 45810690519272430 13866183914358034) (.w4 118853258019406230 275220540107591618 91552719122276386 150382591317051906))) (.seq (.seq (.w4 131669126746148718 212727806627102 150102426309697558 286190238897999738) (.w4 293231133386413258 90181761303777138 144611048655490089 125749111360361323)) (.seq (.w4 208648641618970378 139263917418286950 174202402628112242 94086848523866857) (.w4 136730728526449954 138138090525630846 115764093007532198 141516108061151798)))) (.seq (.seq (.seq (.w4 146024092862582630 139264325449880946 111259320754474838 67208088570104918) (.w4 57915707855931146 174874672510469690 118994940163981906 32862639483063522)) (.seq (.w4 224828148385644970 214844926440965286 138982859062579126 131669126746148734) (.w4 150244606880980398 146164701372548582 138701049079076210 118577048659886598))) (.seq (.seq (.w4 139263990575861926 89581161591934806 90144068643261118 633535652468983) (.w4 190351565445993818 224831764942100886 58618914193083438 136589209308825142)) (.seq (.w4 74102224146735478 267331196296956646 240458818680455174 138701023298261166) (.seq (.w4 193166663221055342 18234711131754666 187260177087663910 139123257232002346) (.w4 47185239924215638 42010516126892054 139123171330171254 12353930243281062)))))) (.seq (.seq (.seq (.seq (.w4 282532232367772713 58196658739546842 115899583235300078 115057447387467914) (.w4 86491576982740831 81982857754904714 56087366057792914 14147469928893666)) (.seq (.w4 11752029350470006 144893670326208226 280287089948164098 91552719128174626) (.w4 150382591317051682 193166663220662118 293235290821300394 94087123507156170))) (.seq (.seq (.w4 139263681346080558 82300461955748006 120263660587126569 109710642638820698) (.w4 82262769276619570 118854129659879262 301674978990167410 293235290931397126)) (.seq (.w4 139263857269216458 67206366329639078 136589209403951923 128987624108264506) (.w4 138279171744800386 193166663220662114 18234711131754666 118577048666447814)))) (.seq (.seq (.seq (.w4 138138090525626014 150241845355939702 96483028122378079 64108840171410330) (.w4 110411911920027194 107883679439458290 205550733400936462 267330869880488362)) (.seq (.w4 218923719514326174 134758196034734898 25826074413829622 150240264668250834) (.w4 150102426309693310 136445551439712046 118577048666447814 138138090525626014))) (.seq (.seq (.w4 85924322320027814 58054473948403202 176559802944261670 89440913734960854) (.w4 109004549940905538 149397257068551818 136730707051483278 138138090525626014)) (.seq (.w4 144647538674441646 119839330718128273 192321104417197402 286052306012805954) (.seq (.w4 273390957186057790 25829166754107406 141515657251720454 301674978990428302) (.w4 118157279819140766 633475603830862 14994815420400806 187260177087660550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 352241134931242 193166663291307166 139545469714239654 276904333852249942) (.w4 110838753343937346 149401294318274558 78322643644256398 56227949010159162)) (.seq (.w4 276940777728843394 112805273813975633 193165821452029274 139268951117336746) (.w4 110870532868214642 101973168885010225 74103409434889482 90150747405356626))) (.seq (.seq (.w4 56367071388174374 150240634028362810 138279171620540566 131664376514809698) (.w4 70727577832734 41447196773385366 144608514475232482 138700958761945830)) (.seq (.w4 214837045137572266 139264325490118714 187259962202197886 149960009482571050) (.w4 27523036353765518 139263990442430258 248199422549528406 172196373677805046)))) (.seq (.seq (.seq (.w4 89441017012358878 65233735051449294 141935468603186774 107461415588273794) (.w4 90145705035242762 170363165701377102 118997959592444598 53270142236432082)) (.seq (.w4 70581357183402 41314611122995218 214839381638186150 138701384086657102) (.w4 193166663221186414 18234711131754666 187260177087663910 139123257232002346))) (.seq (.seq (.w4 98166182826413910 24424347497169267 187259962113065478 149960009482571050) (.w4 8240651880079502 192321954810372158 101123555668202786 7109233981851378)) (.seq (.w4 635030294431010 267339215245739310 13866248228241842 150382591409201174) (.seq (.w4 146019398463197030 136731050699722810 139263908715372926 187260176960790470) (.w4 192357177849613610 39204150142108969 120264360766932258 190352897100287002)))))) (.seq (.seq (.seq (.seq (.w4 274791661955779386 150382591295298990 136735418631393118 139123171251391794) (.w4 139264325449880946 107743391841619798 30612914253137462 287322911947037710)) (.seq (.w4 35255833902252050 125751817125304286 117305471809818306 44407090780509530) (.w4 58476823806805198 139404500249283862 150102426309693494 136445551439712046))) (.seq (.seq (.w4 293231133542518646 138138090506360010 86629848007806150 213570442229255502) (.w4 111956674303820994 56087778216184678 273812452455812854 43277162203513786)) (.seq (.w4 136731059249679666 217370418820227454 35824251480775970 187259962296303634) (.w4 136449455557119274 193166658926088050 138138094830686374 207517686610038799)))) (.seq (.seq (.seq (.w4 127441315457597478 290135720445283622 64107805084291462 55945881125199510) (.w4 193309311942855730 138560277196246006 267331016033242986 150241587442294050)) (.seq (.w4 352301367889654 193166663291307166 293235290934284458 136729341233272010) (.w4 138138090525630846 21462691391049894 21497898414577418 115901408469392057))) (.seq (.seq (.w4 58199682411727246 56085682319198314 21466356124557062 140248504318105350) (.w4 252695356760720674 5141095206952290 117305484787779446 149115953928804574)) (.seq (.w4 18229093315973266 217370418820222150 214980832296769574 136452320027804666) (.seq (.w4 41447196899086202 14996176939713842 144614325591408650 139545800466829370) (.w4 118577048666447814 139123583656594150 21181955414265686 21501240037940238))))))))
def a6 : List (Nat × Nat) := [(148,7748509403795093072894719785705531),(1242,691528876158037089932820604582939065909372),(1237,5664830333567094580461007463200307699236962363),(1076,691537848386134169484839675332115870204028),(1858,628946083033029692499752919099),(697,8855450577456661061678),(1027,8855450577455989743663),(36,88066527292334287587753228061060710447),(2062,8855450577456661061740),(152,1287469105774314744651865591885544002345528941763522871028796596019239)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150102426215318113 139264321144819494 277851642467520342 64530133690156606) (.w4 149115687582763650 118577048533143698 139263990442429990 13581821802024790)) (.seq (.w4 152493554928391942 27660008292946198 217376659341115910 634411966994470) (.w4 118577048659892902 146019398460842126 41587938576368946 214837036547376302))) (.seq (.seq (.w4 193166663182651406 252703018842001578 139123583656595250 13589453924175702) (.w4 16153176594257670 227643383496115073 147005759091054234 138279141616845258)) (.seq (.w4 116320090433458046 214984590260115490 139407807283266554 286196320484266038) (.w4 28222327011872934 138138090506360010 217510984633718823 35824251476450318)))) (.seq (.seq (.seq (.w4 187259962296303634 139123171483127082 32159944301809530 71655125614602) (.w4 41728680374633622 214837040842473786 193166663182651406 139545469714239654)) (.seq (.w4 286585570377666390 187259962191452918 193171151461616938 138138094830686374) (.w4 67204704052486099 290279816612744694 352301367889654 214980926741742750))) (.seq (.seq (.w4 633565691583778 139404800896998054 193166663227215742 18234711131754666) (.w4 149964527788298022 139122625923588238 111817919938400086 143485152940857874)) (.seq (.w4 112809710554909314 136729341261844622 125750966872510110 18232318826322982) (.seq (.w4 286192678423695142 193171151442482378 139123257390338218 134724245444038486) (.w4 115336255271278598 146019402758557554 150101107798511674 261532605091614582)))))) (.seq (.seq (.seq (.seq (.w4 86346561709611014 154187043369980214 38359265845516254 633428252623902) (.w4 217657855240638554 107597986938684658 127439816732774046 253545399269920246)) (.seq (.w4 136445551250181510 138560612237512630 139545473998851942 139122625923588038) (.w4 193166663227220110 138138094830686374 253686367672050046 118577048659886594))) (.seq (.seq (.w4 114213052562874510 139268951117335270 253719083548872562 215966819215939541) (.w4 54113892882384358 128991167265308674 75088451719205290 116320051867222370)) (.seq (.w4 253683040056317418 147708488930887470 138419539741839502 119279481814191998) (.w4 66221160923335854 187259962095504934 141519552780898162 146019398533973082)))) (.seq (.seq (.seq (.w4 139264325449880946 154179050227040322 115484315568374850 45394451032936278) (.w4 74667536264658946 286193941214465262 146164830331802826 114212111924925810)) (.seq (.w4 139268951117335270 212623736949116786 253686081110214445 10632168032371202) (.w4 149112500672074014 139545452523622546 127439816595415422 118577048659886774))) (.seq (.seq (.w4 141519552780898162 146019398533973082 139264325449880946 18092718346440534) (.w4 44127759014628658 37084347523204262 139545452526378274 139264325490118714)) (.seq (.w4 24420950080430462 139122625923588038 37128461257740118 260581315987838281) (.seq (.w4 214836327988396394 41729397594855146 35254755865722882 216385020103427058) (.w4 139545473998324406 139122625923588038 193166663227220110 138138094830686374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115478105046327678 55947573525513247 96902698053869194 279438000475933218) (.w4 131662804442750258 83670320250816302 150241587443470070 187259962211766414)) (.seq (.w4 150102426446662954 127439816579288238 139268951117335154 117450010448826226) (.w4 41310080132226067 206400329208635082 146164830351331254 139263917428118898))) (.seq (.seq (.w4 288481243172638578 18088484632861421 178388346614254830 108723062237631742) (.w4 55944867551840758 65233812335953466 118577048659890354 98167883604893838)) (.seq (.w4 139123257390337838 37052462885179222 155024226892055310 149114240199367698) (.w4 136730088621543570 149959683062964606 252874297842536306 58337396226199705)))) (.seq (.seq (.seq (.w4 149115915404385934 141520342932459366 91277467588168878 286193520359968134) (.w4 193171151442482378 138138094820462762 290666897231515814 66788736552078354)) (.seq (.w4 252838735619755398 118577048659889702 136731050699726990 138138090525630846) (.w4 118860760209789094 41870749458043290 228205856805552562 25833066504460198))) (.seq (.seq (.w4 139404719330364918 118577048659890046 146160337958670194 139264325449880946) (.w4 98168038393581398 207521702428056815 34832547850687206 214835778160886094)) (.seq (.w4 1337390740740174 131667606320514314 138278136464083030 293235290934284154) (.seq (.w4 98168038248747062 39480484168008486 136871788188081170 138138094820461958) (.w4 104500734590423206 273947245647826966 58199330393753234 91270312247105002)))))) (.seq (.seq (.seq (.seq (.w4 149115687640829318 119279602143662258 301674978941799598 149960009482571638) (.w4 123750050047794414 136590884352235930 153475160964009238 227503260180088322)) (.seq (.w4 499249187856418 228355287197745174 232850266829160546 18092444515893278) (.w4 39484817703245838 138560234376987430 187259962202591078 146160337958669610))) (.seq (.seq (.w4 301674978990167410 149960009482571638 210867659002285374 215412068123046) (.w4 242701895571413182 115623523946135582 98168648137774450 286190234581015570)) (.seq (.w4 118577048666443942 273917744585052018 87192481249565842 262972015028674390) (.seq (.w4 242705687849802486 141519281941712374 187259962212814990 150102426446662954) (.w4 301674978941799598 149960009482571638 24424251951520786 86623926245986038))))) (.seq (.seq (.seq (.w4 189504997582507678 288730188205196854 141515433722316650 187259962211766414) (.w4 193166663364316458 136729955414249642 121811081693307262 138138094820465394)) (.seq (.w4 41843030704197798 83674993099605134 288589905842078054 187259962202721514) (.w4 193166663364316458 119284227770880170 260577510772247270 139126414023794702))) (.seq (.seq (.w4 288621980660993910 101829596604603113 67210957642729546 121811081726729454) (.w4 98167883729279730 139123583807852334 273638069199638390 206253952607914950)) (.seq (.w4 109848790189282154 56367088599239598 96900726498199098 120123773622752666) (.seq (.w4 119278463884791122 97358265072028182 174869264990931841 96760190884844994) (.w4 105244855778347506 0 0 0))))))))
def a7 : List (Nat × Nat) := [(114,1961820302394028390594500288901201887612979668494890156038),(1545,2292888732315224430897348880157481892575817142536650539055),(1668,470984694357763235791877413555153629044810),(2143,15101165703),(691,2843689420111241951163758828441297669988810909),(747,57903085252639291038114817961413837762665125332035878603391912905791327043680)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 285629702674910125 119277793875921742 141655900679639206 141520089466080594) (.w4 129094432342614398 360423157209638 153052467424460802 142504453025500386)) (.seq (.w4 106611905414369942 141516090853757414 139263968967725206 187259962202722170) (.w4 149960009482571050 96759138626374866 105064858196708614 109144291162001342))) (.seq (.seq (.w4 93805197541575726 105238546692383102 266065190259068277 253820075390600086) (.w4 106329648654781538 115195466130459902 142218159223016190 273667699074600926)) (.seq (.w4 174869660137883806 105063883076865138 59745003041393138 101966017615306950) (.w4 284650046427302682 94372850647375578 139264325449224330 117595120224903110)))) (.seq (.seq (.seq (.w4 138138090506360010 115619512570548154 141520089466080594 97323497323438462) (.w4 96762621986638603 118579733022836278 8803735013657810 118156974935576374)) (.seq (.w4 138419900519747510 250481172128927602 271136107989376609 63545709836962862) (.w4 277754442133997110 149960112665468558 139122625923584170 115620173995380566))) (.seq (.seq (.w4 115478551699197266 142781779064195790 97364363916939230 248900138802945633) (.w4 110271247520828458 278591578424282034 141656639364603506 93805197560319934)) (.seq (.w4 112810303310995222 241862735022230282 92960463536982526 96758734840859154) (.seq (.w4 285632670502554306 141656600711858894 99469662592371306 6686188225761721) (.w4 125889685505376490 141515150405999746 139404732215005354 139122625923588038)))))) (.seq (.seq (.seq (.seq (.w4 119987657526939478 97358784950635114 109145502147086689 84656333094589290) (.w4 97328372264928822 293231137710607130 139122625923583246 93805197580373846)) (.seq (.w4 112810303310995222 193024706086996499 112243324648496034 142781147709508670) (.w4 278598574923384386 141655316508515954 93805197560319934 112810303310995222))) (.seq (.seq (.w4 117304947956812555 118856139779676238 58344405692909138 109712549539809818) (.w4 72075996496062 269168875614707898 139264325449093258 187259962202722170)) (.seq (.w4 149960009482571050 280000095790375054 99434478220283830 281131368709786379) (.w4 229479482032062466 139264325442011370 301674394864783226 149964527674395986)))) (.seq (.seq (.seq (.w4 118577048419508366 272370461141831538 122657177131483378 167415478115700202) (.w4 161218046448180690 77619304223809122 96197404111211782 107034207873864554)) (.seq (.w4 84656333082528682 55945958446139314 99996955702664790 149397428905516982) (.w4 138841760797626534 141655870747905914 280000095790370750 28080571624132534))) (.seq (.seq (.w4 139122625923582730 223424607912431446 150101107735858530 121920668750778226) (.w4 229613214661023542 90989558831186154 139264325442013542 16968073739177850)) (.seq (.w4 28086077630914502 139122625923582730 100002701117722454 244535107691290126) (.seq (.w4 139264325449879478 138138090506360010 99434478220282474 83672144665872742) (.w4 100001838925815706 139123587961524150 109707734880423766 209109929860859446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142218008925244797 278598574923384386 251574301501365874 281123135140069794) (.w4 99431553145444558 286193941160464558 138138090506360010 93805863441469606)) (.seq (.w4 112810303310995222 45247487097080587 209069213550976574 138279171544254322) (.w4 115760911481114466 16536992172806198 3033533525721094 197947318200110314))) (.seq (.seq (.w4 141520123738522018 16963121641890174 187260176960790470 45286502518295850) (.w4 84692402346990305 117307065237310949 99999322129763650 86204295128358510)) (.seq (.w4 245384124059684330 45250781262580250 28077169913436542 138982506865164770) (.w4 280000095790370678 146018178670857350 141797600232546234 109707605938733474)))) (.seq (.seq (.seq (.w4 774655608423990 70461320274282 139550426098507574 118577048659890042) (.w4 293231133404630898 125048838416013695 273104147812256798 139123583666822766)) (.seq (.w4 280000095790370746 146018178670857350 141520123738521790 109709087813209982) (.w4 229622418788648502 139119795538003207 84626728862814070 198232576021989798))) (.seq (.seq (.w4 138558834210703718 112809641841594218 141661003053337818 294776376741793962) (.w4 272401224878063750 119980089764943930 281123135266951222 139404740956983222)) (.seq (.w4 118577048666447814 138138090535590270 118155781074783586 146018805757969670) (.seq (.w4 281123135140076526 139404740956983222 139122625923588038 45291235582349142) (.w4 117869340879166121 171492359740657038 235384542454418254 118152001450085470)))))) (.seq (.seq (.seq (.seq (.w4 118577048659890042 293231133404630898 280000095790501818 86908841756659638) (.w4 207661705411336739 167832566590278894 86912582647486262 121108283258899834)) (.seq (.w4 229614593146292082 4715154737929198 72076045910102 294783884237676474) (.w4 149115928156249910 139404719330234538 118577048659890046 293231133404630898))) (.seq (.seq (.w4 280000761530617786 115760026869501878 49188732560444170 22588974648459854) (.w4 109145566571597510 109705617375302506 99995692851595762 138845896967659222)) (.seq (.w4 119983031817015150 301675125140032106 67065195027827846 131809606675661314) (.seq (.w4 99433086483503910 138138090506360010 20795731423203498 133070939540750901) (.w4 77964495880774 230458060475272502 138841765081714858 118577048659890030))))) (.seq (.seq (.seq (.w4 293231133404630898 141520089466080594 49226542282383742 133071652581872393) (.w4 117305471932633794 187259962174932342 119983031980592426 301675125140032106)) (.seq (.w4 138138090511338630 49225816467640486 86905543125438177 265931904788529154) (.w4 55945945588501606 118152001459389814 18092229882085966 67204197355163074))) (.seq (.seq (.w4 150382587030212534 286193919684841310 138138090506360010 301675133742289062) (.w4 57916510960422230 38352118924214863 7146681828835530 137010721705105253)) (.seq (.w4 116460823534308746 15277557516275362 273385738675224594 228214390931785270) (.seq (.w4 150382325007321806 139404732215398246 93805197580504958 25828363615412606) (.w4 97359738171756026 0 0 0))))))))
def a8 : List (Nat × Nat) := [(644,631425893264617686271238660127),(706,9408979012003392708639),(1935,1277601272043971082513138556933),(601,404122560908780476324590604504064181027645802581188753),(411,9408979012001714528287),(147,9408979012003191382047),(50,88065817237138252446997404517992210437),(691,23295503695519401284744054036873963635545718644741)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187259962126699213 149960009482571050 22592147616669838 121951402397208262) (.w4 174869660242346886 109705389742693158 90707018745186802 97328337902832410)) (.seq (.w4 57914110083138270 280000675591818458 150100850032314986 293231133542518646) (.w4 139122625923583246 99475426289454934 117023893979991777 28084269339578106))) (.seq (.seq (.w4 150100721095740686 293231133542517514 139122625923580138 232151534920372054) (.w4 260441837046398982 171914782909733370 90849512719062042 258186553823268662)) (.seq (.w4 138982498275102554 293235290934284150 125889934682033982 118577048533012650) (.w4 274089885800533874 141519943401933702 273244640455624890 258227313154265262)))) (.seq (.seq (.seq (.w4 137010721715983389 116460823534308746 275213865825017002 286194263284981358) (.w4 138138090506360010 301675129447321766 154465408731356331 129129422368082766)) (.seq (.w4 17666276505357986 149111920832741858 118577048659890346 293231133404630898) (.w4 103795686796890042 188522330542215463 230461818443339934 123926224228653470))) (.seq (.seq (.w4 96618139189451686 141655870614604466 187259962096951678 149960009482571050) (.w4 272263153459372174 244537061867985438 90989558736686902 138701023309270294)) (.seq (.w4 286190475272982390 187251479785443494 235282111797988650 170085195493477769) (.seq (.w4 212447020397822606 224974155827318434 243266078156325662 291964100871527534) (.w4 60731896380591250 96760190926527006 149113157829724738 25969595026706294)))))) (.seq (.seq (.seq (.seq (.w4 293235290896928574 301675395714190622 149960374542467306 138138090506360010) (.w4 6513823877237370 73196986371278 280286823501072894 94369199720958542)) (.seq (.w4 8241022296333834 141515734399124194 138701019014566058 118577048659890026) (.w4 293231133404630898 258221141435289534 237781997488770445 149960340198199242))) (.seq (.seq (.w4 118577048502866062 197006505716420466 133634366309341125 196964943290240662) (.w4 98027201926727230 278598205664724546 118854134143585518 223142807767423666)) (.seq (.w4 246079698262366978 150238057177093558 138841765092855950 115620173995380598) (.w4 301956862106210358 3033533267378366 301675125141078018 286197561817894782)))) (.seq (.seq (.seq (.w4 138138090506360010 251399149592187046 125327431428802646 245379412462211774) (.w4 113507724353673954 126314672721825278 138841760865652066 14707211507142586)) (.seq (.w4 294776376699848626 281123135140076526 139404740956983222 118577048659893418) (.w4 293231133404630898 11334884868266183 124767406258061350 188521029003840994))) (.seq (.seq (.w4 101547627787391858 120545505004292882 138701023378610946 14707426169130862) (.w4 292100663531208822 251577256296254342 141520123738521686 139122625923588038)) (.seq (.w4 273104001971982502 139405067229532090 214837053727769594 301673686320483634) (.seq (.w4 138138103521284154 126312684154558703 118577048659890038 293231133404630898) (.w4 22873464673178655 75090938409586138 164033006663830766 274089937328872038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142641810369224254 224553472451743718 149115915304114946 146018178692484962) (.w4 11751784428412586 294776376706400674 281123135140076526 139404740956983222)) (.seq (.w4 118577048659893418 293231133404630898 113510310088578079 92256977819736470) (.w4 90991800620227330 122656399858801914 181203048876015850 14708890803575790))) (.seq (.seq (.w4 294774671559819350 258187382968622902 150101086275571850 286193941160464562) (.w4 138138090506360010 141797342675669158 90396532180066686 284643307596749958)) (.seq (.w4 138138094829768630 96166730736274030 55946104579885630 256920006693953722) (.w4 90849512890501906 139123587961524150 301673673290747734 90988523688729735)))) (.seq (.seq (.seq (.w4 256920466257026730 139123587961524150 51271471950925654 248754921736310694) (.w4 35115444524619738 33004201854043046 51861766607011862 14707533551436862)) (.seq (.w4 43559934353276942 141512337198488322 301675064879550326 149964527675575614) (.w4 139122625923588238 56933318978015062 137293154621917722 8514886720232226))) (.seq (.seq (.w4 150101107750407386 138138090506360010 258185789386066698 56933318783115646) (.w4 137293154621917722 139123587961524150 120795542090354518 22872940769514262)) (.seq (.w4 274094945300581774 245097215835049242 118577048533013130 115194705945104242) (.seq (.w4 93949865059490950 4722585070013650 139545538555740162 96759843018968954) (.w4 301679802150751110 90989558736788615 301675021929615526 285629775862729363)))))) (.seq (.seq (.seq (.seq (.w4 137009682333894266 244393554313678218 149960112570964894 139263990442561678) (.w4 93945797590454102 120795791198461098 119702480401400458 187256753826761490)) (.seq (.w4 281123135273241898 95213165167447990 121958029520997254 122093235320328362) (.w4 51338214517575846 231872573614528225 273386176843157882 198232456805555826))) (.seq (.seq (.w4 68049395355946138 95212636760900002 25973524812334646 146164461128720314) (.w4 67065134904446302 150100850159847286 139404719330234546 293231133542518654)) (.seq (.w4 139122625923583246 115620173995380566 258185789386066698 256748204701458814) (.seq (.w4 51338223187466646 27381672811234181 140394215367315030 146445721337011926) (.w4 33004506664996126 244537826443591682 150241587686870466 141655870603595946))))) (.seq (.seq (.seq (.w4 18088278422135166 293231133542521990 138138090506360010 774169180081306) (.w4 187259962353064942 149960009482571050 136980439150567566 251572450199936498)) (.seq (.w4 286192717104749702 138138090506360010 210305224626606246 243272378645808270) (.w4 90854279002689394 286193464327474998 301679754964440266 256923962374554598))) (.seq (.seq (.w4 139123583619502250 27379597498224470 90851724660250518 138701023309270294) (.w4 286190234581016958 251575723213918374 138138090506360010 137149303148943195)) (.seq (.w4 184158459094042030 55950309450254022 33011056390638898 642469250270070) (.seq (.w4 32300419709468674 14707533562577686 55106356888403982 141519269266523350) (.w4 139545473999114078 253154424177364238 0 0))))))))
def a9 : List (Nat × Nat) := [(706,1148557008300990495),(1834,1148541610507690015),(1736,623989789994360428549193826320),(249,1148541609097568287),(1767,76170628391217068407488528),(676,1013424824184078352),(1825,1148541609097551888),(364,1272629563430137738121149882373),(1787,1013384138495090705),(291,309519164853734016214594953221),(1916,1148541610239254559),(1494,68009788700400372989288465),(1798,17431757054545522190991320046942695439735703972588749494874629974509279954451688318432630231653351429)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 244531938156421501 118577048659886818 269725443092193422 251572450371640490) (.w4 139123583619502250 253152629012762454 195979905410734901 285634848050710070)) (.seq (.w4 211039327774769154 67067832265674550 137296882519055858 256919796145265646) (.w4 99438914728035302 138419909109813174 139122625923588038 301679754993667926))) (.seq (.seq (.w4 96339176795966219 94649579490844182 281940644671196314 149114308877688330) (.w4 96761805830426770 301676521020524086 127582151809763970 150100746970925834)) (.seq (.w4 168675444487721126 121955474240765954 270993815798876010 55946104557211130) (.w4 131803318671843586 118577048659890354 127581421840572558 150100712587332362)))) (.seq (.seq (.seq (.w4 282007318708293490 225673406559486853 297171048625934050 117588209544529762) (.w4 99434929021326538 149960374553874290 137151635348037887 123927473888626230)) (.seq (.w4 255517046924710554 134904516904550818 297175463846283678 139263968959733582) (.w4 99434928999047550 286190475131817782 138138090506360010 164283632142717094))) (.seq (.seq (.w4 18088488905023182 187259962212551918 149960009482571050 214386517307498638) (.w4 117449061357782498 156012228424437498 74665079554121186 115057911338701366)) (.seq (.w4 138279137260801974 286193941160333150 266630060327769290 118574798111448782) (.seq (.w4 138138090488532522 96730307613626538 270150391600450666 277467679890411002) (.w4 187255817561115866 94655167313284394 138138090488532522 156749841686532266)))))) (.seq (.seq (.seq (.seq (.w4 70749059225593 211039980625665506 285630316848549258 141519801874321746) (.w4 139545469713453198 293230175672672198 255513099937058134 137011409053356390)) (.seq (.w4 149960374517829162 255553300872236914 125890471737106253 266631954373216090) (.w4 187259962200362138 99434929183984938 149960374553874290 4011862604160411))) (.seq (.seq (.w4 36244819010065410 263108740926603402 138841760786616466 118577048659886814) (.w4 293231133404630898 224975908351411207 297878404011462718 123920146661573638)) (.seq (.w4 66219017756806650 127582783172052842 149964527675576490 139122625923588238) (.w4 118861056360812374 56367080185208538 150382324958299970 141655900713979750)))) (.seq (.seq (.seq (.w4 99434929191849918 149960374553874290 96760435843440131 112801545830596610) (.w4 269164636453145194 86626585002839802 141519793086074122 139263968966938766)) (.seq (.w4 293230175672672198 139122900715250046 36244479678943062 274197969690238362) (.w4 214839617933352446 233272436477329674 70426764712642 134905096946516386))) (.seq (.seq (.w4 141515128772168110 138419539742888078 127587739586465654 149964527675576490) (.w4 139122625923588238 99439172372336470 243268937476970086 154740870699221410)) (.seq (.w4 118856414627961986 56367080185208538 201749158860883778 149115687750403078) (.seq (.w4 187259962201673874 141797342675668266 99434928999047550 149960374553874290) (.w4 277894415064538523 65380811878105354 118577048533405622 90990507929702330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 266629944218158086 138138090535723390 274059323850952870 250308179558993202) (.w4 41313571743928382 14707533537148946 87190991012961222 270288315738294686)) (.seq (.w4 121953214827398150 266630768809019926 149256657037494914 139545469703622826) (.w4 139122625923588038 301679754993667926 77620724764609290 99997329268870174))) (.seq (.seq (.w4 131382450548313222 147281818291998382 34558477447663902 109706029685735842) (.w4 352967129368118 146159508956972190 293231133542515202 139122625923585458)) (.seq (.w4 141520123738521686 138560311580893566 270325746398076314 113507883270345957) (.w4 250164911261190678 18093015989817086 117595120224903110 14711313218737354)))) (.seq (.seq (.seq (.w4 141519681618640898 138138099115827582 121534455611956739 115477976351317506) (.w4 273102812051216950 286194267703418586 149960039528207562 14711523693633678)) (.seq (.w4 139545538555740162 151929638533926778 64530799223835050 26952940625268878) (.w4 149255141076180378 247068488778484354 187259962088560122 149960009482571050))) (.seq (.seq (.w4 157421071031443598 197951093572567774 87049742424416150 64531658217294254) (.w4 149256657006825694 187259962212815018 293231133405547818 37929201942072074)) (.seq (.w4 139545538555740162 56085879955591034 94690351801762558 240453681898004165) (.seq (.w4 286194263177239590 138138090506360010 99440242058530982 120649869491772826) (.w4 150100085433245382 139122625923588038 301679754993667926 197985350357682954)))))) (.seq (.seq (.seq (.seq (.w4 112807034842061729 25966841962368538 94367142495591090 187259962182797914) (.w4 149960009482571050 109707825055604878 301678943379719734 167937889013664386)) (.seq (.w4 128004630544452742 286193262449984182 293231133386413258 266636167550274606) (.w4 150246475169599762 94648995442003826 299704360962986162 19915043964784034))) (.seq (.seq (.w4 119418127662259810 280000675601255454 141656519134087786 61010326212382654) (.w4 294776376711908266 87046559712873090 281123135150953978 139550426098507162)) (.seq (.w4 286193923979939706 138138090506360010 122761717981057190 22026114978226502) (.seq (.w4 103657023607341378 113507883346105110 112808520886716950 153758362478382390) (.w4 150240157369174650 138982502570201266 139122625923588038 11754614945157286))))) (.seq (.seq (.seq (.w4 141520123738522018 61013916842266494 266636167550274438 218079564071543166) (.w4 90994450747956054 139268852318149418 139122625923588038 146160337778188430)) (.seq (.w4 6689607124328106 141519681618640898 138138099115827582 244642981167041754) (.w4 138556845425759534 118577048659890022 99439984227061618 266635750886408278))) (.seq (.seq (.w4 139404740956983222 94402558787653462 168681394042247381 298439885156845402) (.w4 6687919170194042 146019604754006018 139264063409823130 187259962202722170)) (.seq (.w4 149960009482571050 223670089117802638 6690178444498998 281132240467991338) (.seq (.w4 139264063453204538 187259962202722170 149960009482571050 246258953141297294) (.w4 3167661018782665 263395356975505682 208373170 0))))))))
def a10 : List (Nat × Nat) := [(1925,89728062326689791105301144240794099865),(257,8301759986933923692574),(1918,745941322321705370413324032420882007851056),(706,17114603655),(1749,68008017907550389759606814),(1589,1732247337292301247677786687260092415150600825839985937728393743269893)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90852489036896469 125893465180144130 150104045409996170 187259962202460006) (.w4 149960009482571050 36278620515147918 300972094568202345 25825769464601386)) (.seq (.w4 66781959068648454 138701023309270234 139122625923588038 301679754993667926) (.w4 76070993003908310 126172620863637702 52151204563847742 125189855037033886))) (.seq (.seq (.w4 99435590474993802 295338364514534098 212727714615230 55945013545214062) (.w4 244115137123524794 190770599649021126 293231133542515098 141520123738521686)) (.seq (.w4 138560311580893566 139122625923583846 61719334013996886 149115945480031930) (.w4 161181639113379698 47926769339011038 191195921765959114 212727675297202)))) (.seq (.seq (.seq (.w4 195416955430576238 30611320799959834 9783276284742254 70461099414830) (.w4 139404740807827254 56085879956115298 294776376666555134 286190457834905982)) (.seq (.w4 138138090506360010 267508819226464422 52144701957934849 59324985372247730) (.w4 148972661045269746 25826104447406226 292100663573414582 294776376666556174))) (.seq (.seq (.w4 9782077979166526 30050965126976946 286190122982376294 70461359067302) (.w4 139404740807827254 118577048522526562 66219855290503026 124167679828232042)) (.seq (.w4 109145686856107346 143344789134707738 185282494753870134 123500945046177498) (.seq (.w4 30612424586889058 9787219230131030 149256657025832238 115618881207471970) (.w4 24418746760365930 293231133542515098 3030101685245130 139545538555740162)))))) (.seq (.seq (.seq (.seq (.w4 212727711338362 55946499607437422 26952940625273018 47924843952054654) (.w4 45391510150251978 274089963094086310 94508807660964246 61721461179223334)) (.seq (.w4 281271461946920318 99435590474730094 25969646518996182 118577048659886774) (.w4 276206269590343538 53132978281582518 55946499820290054 26952940625273018))) (.seq (.seq (.w4 10317605649588606 198797000189345914 126172809746253138 115619435402174406) (.w4 118577048419370858 99435251163008522 113934097640034470 76071238901073255)) (.seq (.w4 48633205491961322 93804312837951466 125189850742066530 213294241406590778) (.w4 21606552407837626 10485915736802670 212813482755642 300967941609160706)))) (.seq (.seq (.seq (.w4 276205900366553274 149256665648533430 139545474009469098 99440241917497274) (.w4 25826104378984298 118577048659886774 293231133404630898 270852644368450927)) (.seq (.w4 286051996756936246 264518993689648782 137293536704267994 25826074335579642) (.w4 149115687611335394 286194271882907794 138138090506360010 301675129447321766))) (.seq (.seq (.w4 196546200029595498 279152810408346018 270855599472451382 185286029595970734) (.w4 56367303366216554 99997277620995646 275220639158176306 264518993691221614)) (.seq (.w4 149115687613827402 138701384086524050 286193941160464238 138138090506360010) (.seq (.w4 141797342675669158 301673673225865066 21744905363752666 54398623523868394) (.w4 63547707074614690 99857042621404906 298434142557767222 248762090139746818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 149115687630606142 139545474009206930 117595120224903110 138138090506360010) (.w4 66783466632843198 301673673287861614 191165424419800794 124487065150493938)) (.seq (.w4 1203722773008110 138565164773088026 293231133542518630 139122625923583246) (.w4 93945797543398154 71341557096386 155024969905282870 288163621761519758))) (.seq (.seq (.w4 284646026359148410 41587938580697014 94513587990108122 26952940625269942) (.w4 301672689740482410 86100374141734970 86065829639949721 286051979586117962)) (.seq (.w4 281123135166939434 6270439781109630 138418844098428950 149256657063054602) (.w4 118859644488327066 65237518919868014 115617884670985786 48910737807967962)))) (.seq (.seq (.seq (.w4 139122625923588038 86105107205394262 86061526048378225 186550175865446298) (.w4 26952940625269046 286194237522251702 138138090506360010 115625053219393702)) (.seq (.w4 121916476791523178 150100085433242174 139122625923588038 301679754993667926) (.w4 300406314297628823 131803292874907378 150101081988468886 301675129302880114))) (.seq (.seq (.w4 137115717516725462 60028599761047966 117023361269306610 148978416081769114) (.w4 118577048502866066 93945797543397226 99435229807976830 139123583666692034)) (.seq (.w4 250868753218113366 300408191196798166 158685102297128690 86065168414218390) (.seq (.w4 141513333454341830 187259962212552846 149960009482571050 99440241917370510) (.w4 286092859037519062 65093882497406133 141654165639202358 286086167523959166)))))) (.seq (.seq (.seq (.seq (.w4 1203722774451945 214836328068750106 274094945254051198 186551125075495550) (.w4 138560612237513014 118577048659890022 48908315273142414 146160337778183946)) (.seq (.w4 141520123738521686 56085879956770686 139127736885904126 301675387011927894) (.w4 244256716608539179 205132338924945442 121528017543299586 274094945397706034))) (.seq (.seq (.w4 70461171238622 134901338753277750 150241587675336458 139404715035267242) (.w4 118577048659890046 293231133404630898 48909311878827962 44545075275407299)) (.seq (.w4 146019402758559750 273667371570663482 60026460836661822 141656836981196470) (.w4 63024416760991678 191195548058717213 62983597547127682 147289020842836638)))) (.seq (.seq (.seq (.w4 34551352096918994 122516195106690482 99434624097258026 115343101315712874) (.w4 279717469707640730 275213865830517674 31877133658165178 214837045137572886)) (.seq (.w4 61862490691670074 153055542642413854 48906700368582378 141520123738522018) (.w4 138701049069248894 118577048659890030 293231133404630898 237217531511603871))) (.seq (.seq (.w4 64531877290247126 23577113475351194 149256657061222122 149960039592173510) (.w4 66783466632847502 284645090190755182 141660818329372478 352966868539470)) (.seq (.w4 118857269439693982 118576039133650542 141520123738522678 115479363490619774) (.seq (.w4 114217041477472086 248756416326208910 154178470413540410 141656867161704298) (.w4 14714701895114650 301675125141078018 143626110 0))))))))
def a11 : List (Nat × Nat) := [(474,123705863954567),(345,1257823553659578506522050126005),(347,123705729540157),(1573,14758408656853790212145),(516,596755107912786123514106724398),(2032,1013397337869967418),(650,5152046510253568243949435665997829),(447,3114405120729756007858443551319860732726912269681496653848),(1095,1379395660259878381254908894191531267052964019265954226181)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149964527788429597 139122625923588238 283485192396541782 190212747901865198) (.w4 121108334639516490 99435594744929206 115337895773408470 279717469718781850)) (.seq (.w4 300967142492671930 187259962299325382 293231133405547818 141520123738522018) (.w4 154179445483966334 274089885875773378 249637335761618654 155872353979276749))) (.seq (.seq (.w4 117735432461684462 279156392362838434 150380778803764186 93944311571221774) (.w4 56086846262676686 273244636160532238 53129374868115630 352967126876166)) (.seq (.w4 118857269439693982 117167620773977710 277887886698422210 244115137207013306) (.w4 138557945189040214 119002653891694438 153055559930550686 187259962305217026)))) (.seq (.seq (.seq (.w4 293231133405547818 281123135150949742 139404740956983222 27521631875338070) (.w4 132365568578984735 18090731043101470 250165590914833334 214835778124710306)) (.seq (.w4 138560513450516278 286193941160464230 138138090506360010 286051979749691558) (.w4 274089885803683738 283485192411088606 131804199140001854 210058335817240374))) (.seq (.seq (.w4 229332095918480322 49757438992646146 138982498285329850 286193941160464246) (.w4 27517806118903950 149960374517829442 138138090506360010 9781944787050363)) (.seq (.w4 118012165828575370 96198993368907782 90849534365078066 139263981841878334) (.seq (.w4 293230175672672198 109707829345453422 284645292044125750 283519860125536182) (.w4 73115163217303702 286053268227294778 139123583670489258 301672694183038806)))))) (.seq (.seq (.seq (.seq (.w4 287742401450773187 150661291699018266 123921280551028394 145878429026156674) (.w4 14708040576211382 137009605124358146 283519860125534914 154182112735068942)) (.seq (.w4 98870175169055790 61152558324844650 284643281795221126 61862662634937998) (.w4 149115928152051850 149964527798390930 118577048502870158 301675129302880114))) (.seq (.seq (.w4 61898040087481098 60452006196350661 4576616334298850 231587988945046782) (.w4 14707692480568262 148972291634561026 66788887055503506 150099565853344526)) (.seq (.w4 118577048659759270 265754630958026610 207244225981652366 114217179958022630) (.w4 155029410919680534 61012654094223170 99995692778330262 275220639149268890)))) (.seq (.seq (.seq (.w4 137297492369677934 149256657058336694 118577048523051178 99435358536273778) (.w4 115476601758878934 231620609379863150 172198151794267021 86764960196529618)) (.seq (.w4 122516194952028450 93945797543398154 294776376668914246 281123135150955462) (.w4 149964527788429182 139122625923588238 149116100085354326 186550425150623890))) (.seq (.seq (.w4 231584359627163454 141513432287086442 114217041511948670 248756416326208910) (.w4 91556034761530426 274094945254053178 186551125053218462 14709058483458358)) (.seq (.w4 281123955476071994 149256657050474934 187259962202722170 149960009482571050) (.seq (.w4 99440241917370510 286050437645536470 184017995345659614 99716064698242270) (.w4 121108334797982114 146864076904270482 138563511251701050 50039274651323146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 292100663573413974 274095254433106822 146021799330520986 14711871654140674) (.w4 139404801067384834 286191175338105270 149960039528207562 138138103416955022)) (.seq (.w4 149256657063054602 56085880000679206 115617884926837502 142502661031954142) (.w4 9784796757171966 298436947264213246 122516023158309378 56368686502057142))) (.seq (.seq (.w4 284648994135148094 14715432236424922 218072740406168862 146164461128718802) (.w4 150382591317053494 149964527788560250 118577048502870158 141797342531227506)) (.seq (.w4 93943766040513290 61862855762321790 283487584642600274 276480511919720482) (.w4 217794869110185690 220746752646517114 137430997294450054 286050832936016338)))) (.seq (.seq (.seq (.w4 139405062937448374 118577048659890046 293231133404630898 115618881359253434) (.w4 217764809498101610 121949482730983802 263819158733914114 139404732111717766)) (.seq (.w4 118577048659890046 99435229807976590 138138090535588010 146297892803222859) (.w4 139541406677270542 159956949498233007 229051819432546366 212319610273966))) (.seq (.seq (.w4 139545474072254546 293230175672672198 267756600192602042 125897734342643522) (.w4 286053525793476466 274193026135822502 39761967807143074 138701113519443338)) (.seq (.w4 125891175897178494 99435229807976386 14714491511702410 293230175672672198) (.seq (.w4 149960009482571946 72694016024544363 28226372877749922 118577048532225290) (.w4 66783466821193658 149960374517829442 121922356672925554 278735695998426482)))))) (.seq (.seq (.seq (.seq (.w4 14708040569786166 293230175672672198 134899917110975930 48915006841757002) (.w4 150101107747262322 250028654373536875 139683471305019994 118577048659890010)) (.seq (.w4 99435229807976590 286052787176148730 149960009482569070 39758342638604458) (.w4 253260694725368771 77998992723250 267761122637841514 48915483595706206))) (.seq (.seq (.w4 139122849180094274 149964523503423318 146303278658913387 256784698100350978) (.w4 137011572030767278 27518295959216474 138701018983891746 286193941160464246)) (.seq (.w4 301679754964440266 99435229604154582 150100746970926586 278766993527742402) (.w4 264519736551743089 202880079630893230 141511748587553842 139404732225097870)))) (.seq (.seq (.seq (.w4 125891175897173290 39762530288345026 138138090535588010 15129715076997502) (.w4 58617179153176726 55949068076519538 265931320583460830 70542723188190)) (.seq (.w4 138701019006310766 286193936865365870 301679754964440266 137431649942310102) (.w4 138138090513173258 39762917014442154 94508162475335410 96761204650347030))) (.seq (.seq (.w4 55946821721460018 141519660087581826 66783556908945246 137292282578931522) (.w4 139123583666685034 229058768761982806 211830118455427 221458523345591678)) (.seq (.w4 276486876992965938 94514017460887150 115334657568869770 37929906499424698) (.seq (.w4 220746752639041954 149115687761680750 139263964673020050 118577048659890042) (.w4 66783466672169102 278768814582203758 0 0))))))))
def a12 : List (Nat × Nat) := [(1735,58989644359469522353450749753565913147),(2032,123705729720455),(1874,68007058537215631057969181),(43,1274576974702559237),(282,1013397336393490510),(1980,1551053872442844813794962835806654453941021871388231966725)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93810265769446905 149960374462254910 278774986450866034 15271364009464217) (.w4 213015278924665270 18085053098170634 278734858689777034 150100725483766890)) (.seq (.w4 139545473999114086 139122625923588038 99439984227061590 39802254399048918) (.w4 31041075349622113 53838387973915138 286193932580488714 149960039528207562))) (.seq (.seq (.w4 286050437645541518 281123135143481398 139550426098500714 120507422646931322) (.w4 150100085433245382 139122625923588038 301679754993667926 278766993654482794)) (.seq (.w4 31602513277554925 203718375781765546 153053378051645506 286193906930489066) (.w4 187254816975032486 48909311727439146 42151850586210602 139549798901548330)))) (.seq (.seq (.seq (.w4 53129868714119034 774466627371014 118438961010516330 277887886655298102) (.w4 149115923857084346 26952940625267998 115617884926837866 179059487627878338)) (.seq (.w4 139123240059735954 121077502247374710 210903585346619398 45394138806291694) (.w4 149115928131208434 187259962202460330 293231133405547818 14716282431014762))) (.seq (.seq (.w4 39766919657620698 139404740956983222 30338078126870358 34559920399909666) (.w4 203725251935018338 139122625923588038 48909311870963878 281123135143481402)) (.seq (.w4 53132617494368126 274089885943922694 56226535930793254 149256425122373338) (.seq (.w4 56085879936979086 66789144524030718 203753646073122006 119137992772226417) (.w4 140107723945090758 170222046019656934 149119106330989690 138701019003293866)))))) (.seq (.seq (.seq (.seq (.w4 48908315273138038 34832732660113346 360757925707834 274089885871965342) (.w4 14714491520224542 301675125141078018 203725797368598398 39767289164406726)) (.seq (.w4 138138090506360010 244075053287279370 290554750323460170 260297087935120142) (.w4 278734441947402494 203724938498081758 138560281525289842 293231133542518630))) (.seq (.seq (.w4 139122625923583246 3035070897523466 71341567967530 212727712522038) (.w4 214837045137580142 139545680283110706 62565018491883350 141515867684668990)) (.seq (.w4 65235431616614546 301672019643008570 236131050716858218 115343045503029557) (.w4 184438151546215654 138419870541874218 14710595978465126 352666259359550)))) (.seq (.seq (.seq (.w4 274089885871965342 277186037537377566 293235291040451994 124490273637601450) (.w4 61014247563921058 66784261383718454 70572912214278 301675124916297526)) (.seq (.w4 187252720887730046 286053521487629610 99435251163011638 135463124894385195) (.w4 116326919363693398 139263964673020074 139122625923588038 99435362975682726))) (.seq (.seq (.w4 139545538555740162 56087022416891770 129380322721596158 242002150834902566) (.w4 37510752054353838 153054834107944162 116464620401925370 90995245312576978)) (.seq (.w4 253543732904526086 214837496328687114 274094597361699378 149256691417156894) (.seq (.w4 286193923979808602 293230802673931466 48908315258064826 150104960340402114) (.w4 70817574490278 139404740807827254 55945013545209686 236131527387586746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 498772617006461 35685412343580390 116460823776921390 240458793054967774) (.w4 6686188251322934 281123955476071994 286050158546456634 141515072919111022)) (.seq (.w4 150101086282649774 187259962202722170 149960009482571050 66824328991023246) (.w4 99434718688120217 187259962308888426 293231133405547818 141520123738521790))) (.seq (.seq (.w4 138138099115827582 129415639009101167 248338855323176626 116039551908256598) (.w4 218923818228979562 115478143729733774 301956741725881054 281123135150948542)) (.seq (.w4 139404740956983222 286190221604752622 138138090506360010 120648705740574886) (.w4 118156489720012486 301675386980730222 253539373506168682 139122625923588038)))) (.seq (.seq (.seq (.w4 48945677359059110 204425112446114849 153057479747377870 243266241347262870) (.w4 14708057563791742 300967120996073662 139263968959733558 99440241915400058)) (.seq (.w4 187259962096813930 149960009482571050 210479494844620942 274094593066733630) (.w4 138138103410659502 13305844283183034 185006538808950802 77118291509666))) (.seq (.seq (.w4 138282418672965678 115479367785451358 161500517976448330 121957127635271914) (.w4 28359392267670158 137438328616455722 118577048666447814 138138090535586570)) (.seq (.w4 123892226160267434 148266946192675822 118857926605479074 116468365646568778) (.seq (.w4 161501368317447562 8234008723266642 48910170719329722 139404732215136426) (.w4 66782972899953934 118577048659886814 293231133404630898 140530675083937135)))))) (.seq (.seq (.seq (.seq (.w4 53557170807576426 146301139612664998 7114207452008558 139404732215398246) (.w4 286190470804606846 137431022822563982 127582151878445834 150100721158915946)) (.seq (.w4 138138090535585134 54399876668825982 18089558303900902 213013071424454674) (.w4 28365568323165554 150100424846803178 139545473999114086 286190470759254794))) (.seq (.seq (.w4 138138090506360010 228242514514481318 221318567425021617 54114760667497714) (.w4 240457032006571754 93806455982329394 128004493102882502 8233424508489062)) (.seq (.w4 96757433642847450 774260210599398 253538587419805238 281132047468929386) (.w4 25826821826875446 139263968967724982 187259962202722170 149960009482571050)))) (.seq (.seq (.seq (.w4 66782972899958926 27515104729924975 147006531096773410 227649525428716122) (.w4 91551327489955506 206395166699357706 138701019017052554 293231133542518638)) (.seq (.w4 139122625923583246 42151850586213130 141520123738522922 11052108476125054) (.w4 212727627448790 300967142482714734 101688840787698046 122093467081575202))) (.seq (.seq (.w4 18226022543723154 30329351903314434 187259962212551898 293231133405547818) (.w4 301679802150751110 139545680138541018 114217041362128726 301674540876238194)) (.seq (.w4 18228410303840738 187260176960790470 280881058025114922 126315703552909229) (.seq (.w4 48910596054654874 150245607753583494 286190221869911994 138138090506360010) (.w4 122063158730231974 18234075466637210 280882557105672118 0))))))))
def a13 : List (Nat × Nat) := [(1880,19037593876854229671941),(474,15100797063),(347,15100600349),(98,37387275821221502490954575204370055216),(215,4766923370681753414237801673097249),(1995,49328189390513097663835927391455935103658816143376)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138138090506362669 48915483738968230 159808257883807535 206391949835437578) (.w4 30338036480282878 293231133542515802 139122625923583246 31877490211096118)) (.seq (.w4 139404801067384834 118157486033803226 138138103416955262 251576947120571231) (.w4 149960112551562762 99440241914089330 121359471060911978 44548244817650014))) (.seq (.seq (.w4 120268144635219294 48629928384077742 121527686718229274 120686075018153334) (.w4 48908315258064142 141520123738522506 212727712518014 55946499605078126)) (.seq (.w4 39204597024628922 30329673941060870 187259962182803246 149960009482571050) (.w4 79026480462930062 158263048836286578 275356742353356018 48628472382688770)))) (.seq (.seq (.seq (.w4 28361466592432806 124626900788645350 150382561259622574 48908315258064142) (.w4 31881364129128650 139545538555740162 292100663573417850 105632480871779374)) (.seq (.w4 301679170763556410 24418729580495962 286193288457159518 138138090506360010) (.w4 127124966667128998 176705088651855186 115757501176284618 9785161827814938))) (.seq (.seq (.w4 285352935046322970 14429421607264154 280842854189695698 138560637978481710) (.w4 118577048659890022 99439984227061618 281123135140071274 138138099115823030)) (.seq (.w4 61018615406855654 95499381710195390 280886048672646714 127019468096348073) (.seq (.w4 115760331554882230 18089742982388402 286193915389873510 149960039528207562) (.w4 3027348562976910 139545538555740162 93247581896509198 150241724979813970)))))) (.seq (.seq (.seq (.seq (.w4 9825646203834234 122236648573046157 80293196110040426 188941922864402410) (.w4 149960340143933078 139122625923584146 301673651751030614 183281161340521674)) (.seq (.w4 122234213096293714 194994266273941718 18226043997194150 121246121683651822) (.w4 148974147030818802 118577048659890326 146164830361030514 281123135176507726))) (.seq (.seq (.w4 61011640509730742 55946499612805018 301675129428582586 138138099125784630) (.w4 271242091509259246 139119782501881290 119842602565862282 113930194638933026)) (.seq (.w4 53129868699311646 55946499820290054 141660616500519098 39483546347180206) (.w4 8520607490312538 71234356055390 139550426098507574 293235290940313466)))) (.seq (.seq (.seq (.w4 251571995019646154 138138090657480982 54121524062163110 122377012230688986) (.w4 286189981305078566 187254816975032486 71341683838250 139550426098507574)) (.seq (.w4 9825010548674426 9785058868530529 66784153864573094 54121523929908590) (.w4 14255437789728014 52150474336437098 8520384291739978 149964527788035942))) (.seq (.seq (.w4 14711523654312078 141520123738522506 53129868715298686 44974834063966214) (.w4 139122625923580710 210860202884403030 187259962204295070 149960009482571050)) (.seq (.w4 251149850342563982 118575549579333798 301673583031551850 161216444443433955) (.seq (.w4 126315638889317838 8522106473743954 9784032370951266 139122625923581182) (.w4 150104960249826058 292100663573418150 93247581896510142 150241724979813970))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14715638344261150 301675125141078018 280881058025377662 126460310805876121) (.w4 139123583788453434 48908315258064726 31736310096371503 133068070502601266)) (.seq (.w4 109711909669899714 78484136987326 137014385345104674 141515214641497602) (.w4 137293008465497950 93945307999568678 18093973561609722 121949302368444358))) (.seq (.seq (.w4 150098569554497066 139122625923584166 140252634916425558 138281456558217710) (.w4 225289793074696050 260858981273765557 56370060904171218 44270442018707314)) (.seq (.w4 148974258654741710 301675133608202166 4715257808752122 117026861595559086) (.w4 295481893817095698 31884383382736582 28358872548835330 99435229620801066)))) (.seq (.seq (.seq (.w4 293230175672672198 149960009482571946 275214050677530831 61011412798605074) (.w4 67063223586326218 149256425129184706 139122849174982586 149957286483529558)) (.seq (.w4 109989698353209726 118995932427782322 76071234639694754 221736003987903062) (.w4 295480167315346682 25407233483280070 237359840863653126 31878460795722422))) (.seq (.seq (.w4 54120438367846534 138841760796840086 137290912509005070 18087801776046886) (.w4 131800926553317318 66783831726037798 138138090506360010 54157319391613098)) (.seq (.w4 137009605193963605 54117161392348342 301675064878763866 286190234566463298) (.seq (.w4 127582254791467150 149960374487424814 138138090506360010 197813783507011075) (.w4 185990863892710682 53128803447670182 351940387472354 148552956592193550)))))) (.seq (.seq (.seq (.seq (.w4 167695402525197298 147986669651171466 18092229767529986 139263977546911114) (.w4 293235290934284154 187253266337563430 99439606258273578 138138090535588010)) (.seq (.w4 280282120465711355 56930364979745334 137289688410824206 149960112693775866) (.w4 138138094820462762 280878335167238078 280561894673685625 67206331993097862))) (.seq (.seq (.w4 244393425490478674 93950058329476490 137433999476589350 139264325442014762) (.w4 66782972899954622 280842450546263406 139122625923588038 255130830720143190)) (.seq (.w4 148972368800974457 141519329426739342 90990297497145514 227791434312163710) (.seq (.w4 74669696618404670 39485148376927714 126032063838094118 138422984251346442) (.w4 25967559195299702 150104960340398134 292100663573415254 281123135150955266))))) (.seq (.seq (.seq (.w4 139550426098506834 118577048659890042 293231133404630898 251571938234834734) (.w4 138138090535587286 251153832643856234 255938074090833263 139263968935741298)) (.seq (.w4 48070801104241378 53833294083065198 204987770473874214 139126671842676122) (.w4 146160135914721446 138138103542386742 255095611848852966 300548609780851070))) (.seq (.seq (.w4 122239685005610358 67066509287297682 212163136202675246 53838344942191714) (.w4 251571999292853646 99435358547677354 20481765015226218 61018615406855654)) (.seq (.w4 294776376699849282 243265571160656538 255095276841271714 286193936865628086) (.seq (.w4 138138090506360010 251154618850414758 48950667883514478 271419279572803913) (.w4 195449739084109234 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1394,702363908766574341412537187500855795064837),(1342,96718751587136348262490137),(1600,85408050778171209278526601790650310661),(1995,15100600444),(1812,15100600398),(1784,15100682375),(347,15100600351),(1388,157160751935885332041593606540476665956405676032675226931452510213)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128145166132123057 14708689117185390 292100659229163606 25973851365908278) (.w4 301673840746241838 141515163225628614 139123240058556582 293230772628688762)) (.seq (.w4 176275716471688491 117451346083127150 4153377372970954 70375191026406) (.w4 284926912914071662 214836327988399734 147704099294483758 234968158371643406))) (.seq (.seq (.w4 138701023298257186 34419264596938602 146160136013024598 53692535201009718) (.w4 138138090506361842 282815944094879910 40181452830219270 35680485909143834)) (.seq (.w4 119563056991640770 52709795066613002 274235497996819662 149397428877460734) (.w4 120120496703869074 38777634206586562 139122625983612406 141661295229735078)))) (.seq (.seq (.seq (.w4 71607845064638 139404740807827254 212727610281814 26952940625272942) (.w4 212166254304862115 259033109125991630 162903653616518166 218923719438959774)) (.seq (.w4 65234740253368214 212817814816230 281132047219490818 149115953921855418) (.w4 120124035623620754 146019604622022338 251710636489641854 149960009482571050))) (.seq (.seq (.w4 234824989889437603 131665454564574558 200766139776697038 9923116281307442) (.w4 40462038640166330 41869404994736662 125752551505200286 283240876336814474)) (.seq (.w4 34414870854572390 146160136013024598 53692535201009718 226802600796036082) (.seq (.w4 139123257249042038 78573685690535766 200767522610678482 9500083376295358) (.w4 139264299679289494 138138090506361842 210198677120061606 36670175434316730)))))) (.seq (.seq (.seq (.seq (.w4 211125565326318 147282681387090766 134761640733514230 250727419779943750) (.w4 43419110979601882 138422301377496318 139406737947689938 38777436637958202)) (.seq (.w4 135604188774729206 139264321136564526 228812920386686834 214983752883575737) (.w4 41453321591527254 352021994996754 52848552522743810 284927020380653030))) (.seq (.seq (.w4 293230806987640670 146019604622022338 251710636489641854 149960009482571050) (.w4 26389724341641123 60030648483515930 115756887077359010 148975602886448438)) (.seq (.w4 34414557312389266 61010940333720134 200906568095303222 141515433895985154) (.w4 126738358263943038 138700413518553230 118047783998001318 118579015504305065)))) (.seq (.seq (.seq (.w4 200238837973847922 117451543858578245 44965642610613454 37231480407524342) (.w4 212010372631834 127441663563866222 38774816783146914 139264325422094018)) (.seq (.w4 251717946617827194 149960009482571050 274057331029643318 226838227571121878) (.w4 18372442110496301 126883794434723054 284962805963755378 126595048176427325))) (.seq (.seq (.w4 101966567437704794 116043717835824090 85647456999119642 138560646597251222) (.w4 34414776355852134 204988062467693554 200202949379690430 14707160148020754)) (.seq (.w4 127446374902990122 141515794540990630 232045149566078846 257761021332103457) (.seq (.w4 293231137688984002 138138090506361842 25975173222076582 139122625983611170) (.w4 301777264709930838 207101036069588206 118579015617548130 301956857740463770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179378508106104918 139404740807823218 116043746869350230 101969432128982254) (.w4 65235427290586310 87186876235841954 131527762346443518 149397162605745130)) (.seq (.w4 138982502580031654 138138103410659186 252448774014443662 117312700494190153) (.w4 43565569277759222 147571895984394022 185425276692929170 149397162652404962))) (.seq (.seq (.w4 138701023308484750 139545473999114094 115761044631789710 118579015497613582) (.w4 85784075568877426 166463520188210182 136452444632455229 41315032032806206)) (.seq (.w4 15410757122981910 138560375889134002 139545473999114086 139122625983611858) (.w4 134721432240459606 136446994491053642 73403815082135030 149256656933032570)))) (.seq (.seq (.seq (.w4 252417145824808822 251709288024709570 149960009482571050 231029699164537271) (.w4 91412166286188598 55944871872759494 301813770786906502 149960378789595982)) (.seq (.w4 138138094820462762 167837818323962246 136448841384926718 91409469094167050) (.w4 150382587029164182 115762693795286902 118579015497613582 85784075568877426))) (.seq (.seq (.w4 15452195182943238 173885893656122277 147289085264200186 113648620700244566) (.w4 163332815353741326 37226592554392222 115337986044529970 45531285551778694)) (.seq (.w4 200770391842030766 212813627459370 294777716891123714 123079256713142382) (.seq (.w4 15414773185056226 149115953921853830 138560646598168722 139545473999114086) (.w4 29631351025897526 115762840008203270 118579015497613582 15450515763302258)))))) (.seq (.seq (.seq (.seq (.w4 99861152985712425 132367930814826878 115756886981807922 139264299679289518) (.w4 138138090506361842 232013452764057766 203017684921325250 65237785361057622)) (.seq (.w4 72080291463358 141660861251914110 150241587536400050 139263981842009954) (.w4 118579015618334586 200203653601759090 135038945307823627 301816665798680154))) (.seq (.seq (.w4 190774632703791206 301952283416663806 149397162610859830 138701023309533326) (.w4 146160337815539578 139122625983611858 250765129607745366 37229233986671125)) (.seq (.w4 118854924391354954 128988135292601910 136448549062517122 40609085612561838) (.seq (.w4 139263977546907734 138138090506361842 85787150823264422 116463813002958255) (.w4 26535220760746386 73117804684581146 237214748274788158 118854133944753766))))) (.seq (.seq (.seq (.w4 210197999621309510 36522638991891746 250729794772206570 149256657058598838) (.w4 139404732226146474 118579015761465214 146019720584957810 15414614082916410)) (.seq (.w4 250765275713051654 123078749720351025 132083801604822606 17806760582648394) (.w4 207101036065918190 4714832644081586 70375238729814 131668499825631418))) (.seq (.seq (.w4 15414614082919382 141517654159858694 139404732215267170 139122625983614846) (.w4 204988607957765974 107314496340859330 292249742077528802 116462932502581610)) (.seq (.w4 149399980155014754 138701023309533326 301956608556342258 130261124670095446) (.seq (.w4 293230802693197990 138138099115823030 15449051312987143 298859971460401061) (.w4 117804642 0 0 0))))))))
def a15 : List (Nat × Nat) := [(842,1843335),(1422,608029383558799377),(1456,43526310699052429322993681),(1611,9408821375023130730631),(2024,8722067536420060037072585440346129),(1648,47757883145125755225358353),(838,42373036981996553372764021446427279377),(649,190835669790595117628713500237685461704954422396944408),(210,43526310690019939019112465),(1793,77074887673077432882298897),(109,631420452471181583386351624327),(898,21293155227300138114917801223871111232850793013736721610842117)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 239327653048028681 36810092509466710 37231621976293386 287739321913642290) (.w4 129973039993921106 61716006677976638 130115619882470606 10203757825298654)) (.seq (.w4 69315203967421658 55944863222531994 130960556073747198 204991232070717046) (.w4 149115928160178314 138560646598168722 139545473999114086 139122625983619214))) (.seq (.seq (.w4 146160337825238870 83818307710392003 124908272674474374 10203757825298034) (.w4 251713316748205846 141797342524411178 55946499646097882 139264321136566458)) (.seq (.w4 252456818430381938 117307456156668585 175573540750037150 144189527568090230) (.w4 117172491172254734 98025376544922742 273526368892815970 203159686284648050)))) (.seq (.seq (.seq (.w4 147707947654779242 115763879391991086 149115928160181442 138560281526210730) (.w4 130816545675087718 3035070984032186 71607877566654 139404740807827254)) (.seq (.w4 55946499632596574 300967142476030138 26952940660131646 130957416307822198) (.w4 293232812726230022 138138090506361842 290556510154494118 239046577626483094))) (.seq (.seq (.w4 53128713458091534 139263719991869446 251717946609828942 149960009482571050) (.w4 128287248016775703 298861607876235578 216391187875300618 85501990699077218)) (.seq (.w4 234965207585589626 130957416294452490 55944773035957254 126743022743126022) (.seq (.w4 139263977546911350 251717946617827194 149960009482571050 252454125493358646) (.w4 116460815080820289 124943920927412390 204143646086861385 132088036376907230)))))) (.seq (.seq (.seq (.seq (.w4 138276178033968646 118579015617810274 149960009482571442 206675464869419543) (.w4 9925804832132522 244116468677149178 92401331690734834 11049514242869170)) (.seq (.w4 55943243973985454 38779781554176006 131387024848920762 85502029355486898) (.w4 148972613630626170 138701023308484534 251713256513408886 149960009482571050))) (.seq (.seq (.w4 117451543759622198 163044403885410103 131660231758389610 139263977546911386) (.w4 138138090506361842 132751923494064294 54261575480312514 259453191304580442)) (.seq (.w4 216389572880042614 136167628244585970 10203757953486626 109710694243441434) (.w4 55943243976738278 292109652890550278 138701023301279542 251717946617827194)))) (.seq (.seq (.seq (.w4 149960009482571050 298405831343149110 135604682471047862 139122625983614838) (.w4 256184713689108310 98447966965139694 138138086240096394 47922713678291086)) (.seq (.w4 216386892802622974 133775129592661070 68470903483207410 18085327763473894) (.w4 234961243303775470 239187688911478970 64951637299104162 251713256513408266))) (.seq (.seq (.w4 149960009482571050 168077728805621814 6547052834261874 175574584589225986) (.w4 40182565226749706 76492472156233818 115758304433347178 105626489450334818)) (.seq (.w4 274235635641687790 90567921689496890 53130152117077938 56084093155869826) (.seq (.w4 55943175432770210 100284473442107398 294783854429012734 141656609471012974) (.w4 136167666894701646 18366785670681578 149397162587259394 138701019014566030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 139545473999114090 251710048179134606 149960009482571050 42157133442782778) (.w4 147571160425405446 65237647923154138 26951231219761238 150241587540860726)) (.seq (.w4 139545473998589794 138138090506361842 168253631474012326 273806495200512666) (.w4 125752573055403738 253539768801499482 135604747108811042 149115953861304410))) (.seq (.seq (.w4 138560646598168722 251713252218310502 149960009482571050 76532265148155702) (.w4 115338209465801301 168253636747659094 36523089833429658 118149123876783082)) (.seq (.w4 147281874016339346 239047599957023066 150101086282649774 139404715035267250) (.w4 136868390760288310 204991854873878618 139122625983614838 258993695315136342)))) (.seq (.seq (.seq (.w4 150239135043362870 199785305461853482 56085832635847598 9925830560384714) (.w4 38774709305540878 141520437398540078 251717946617565358 149960009482571050)) (.seq (.w4 76497080776066870 199779422631010395 26956638658694646 61152150294169186) (.w4 141515077160730906 251717946617565358 149960009482571050 198938231773107759))) (.seq (.seq (.w4 143908460696374478 150241587650168626 64848416408670350 281828540634305185) (.w4 281866555460618054 293090155432840949 150100850160241482 139122625983614838)) (.seq (.w4 256327096149938006 294642807567878454 66080088609070694 280423940493739826) (.seq (.w4 136448931520646322 189084992583700270 99293650281763758 62419234390215174) (.w4 141513488105145954 293230806998519982 138138090506361842 18369796502261926)))))) (.seq (.seq (.seq (.seq (.w4 76496921898582522 63725153707820854 236230371805173549 56368265395115270) (.w4 273954023023513582 114354996926291742 136448931444101794 141516090886786862)) (.seq (.w4 149115945339261102 139123596551590034 181660531733237622 124906683670139241) (.w4 298296098270938686 274235343416398730 116469220318449590 81877523605032894))) (.seq (.seq (.w4 123078745571790505 149395341568970418 139122625983615118 124943259512541014) (.w4 131947595274718041 150101081988468886 70759987910611122 124346598442733389)) (.seq (.w4 70724399810547290 105063883135848550 55945176701142146 281132129040007170) (.seq (.w4 95493519196884922 65233945487149534 141517641306670650 34414574492782766) (.w4 138138090506361842 204986134103396518 17803852878645374 81809763121438810))))) (.seq (.seq (.seq (.w4 281828935800785966 129417335447163554 136875090961305418 17809389019139922) (.w4 76499717759369738 149115928152049462 139122625983614838 200205332944981846)) (.seq (.w4 89440839647599622 273528679566744694 74528156019659026 149115928160178102) (.w4 126878752298176690 139123583645585342 108968335876231030 200344515737362018))) (.seq (.seq (.w4 122801801651751246 9925624364207574 207096625119428878 127720630090138122) (.w4 150382556964653182 34414776355589986 128004656337329138 252418795074426562)) (.seq (.w4 3035070984032186 141520123738522922 105062397055405950 127446791566855214) (.seq (.w4 139263990442428214 18089741970804566 251713230742815010 149960009482571050) (.w4 46269921224593947 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1456,5313270347902824464401),(1793,5313270322611708215313),(299,58034859457032419988054033),(1699,61662301187814145405591569),(699,8600781616845832607756227345178664),(434,11034259755356345789751990405423128),(2002,125433064340495539532521518),(581,14026033750258156910172626519883096399337207892450942880465897054066163729),(502,82088550804794207886797896458200530990),(461,76772656258736960909328401),(543,628931877638180926084742365201),(1158,82212269004117396997644305),(328,9087153402998816025625182891876416)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127863678298424609 155170998800027042 244112706171765018 128004978478486830) (.w4 118579015759894210 88743900612855270 127159905153779254 84798221733529974)) (.seq (.w4 257766819631925374 281123135140074010 252417004084596262 64954261579829418) (.w4 139404938384183154 52390942139420542 164737132147967314 18366785662684686))) (.seq (.seq (.w4 127300938921870626 117447648167135606 69318188974671998 212813484852710) (.w4 281132047468920834 127441706391642206 139264325442012982 118579015618334586)) (.seq (.w4 146019720584957810 64993238458372154 200344996806724641 124626793385363790) (.w4 190773198085095706 257764156713803682 61012907497296410 72075996498394)))) (.seq (.seq (.seq (.w4 281132129079992086 128004617704116158 138560638000238118 139545473999114086) (.w4 138138090506361842 252418795147169958 94232172076697398 169522510810811530)) (.seq (.w4 62565022916611674 73961181767730750 109705282533793498 167834155846929322) (.w4 777683525508822 301960920686069302 141656609483727210 149256657057812406))) (.seq (.seq (.w4 251713256513278122 149960009482571050 46515073502480774 73966679243136931) (.w4 112944392216055378 136730634025111338 251713247836970914 149960009482571050)) (.seq (.w4 252135322011404678 208928248258169902 136730633960099122 281131965790492638) (.seq (.w4 150101107750405098 139404732215660722 146160337814228862 279717744670709735) (.w4 143624318463188622 169805580136810970 136730307605760334 149115945331921034)))))) (.seq (.seq (.seq (.seq (.w4 138138094820462738 106331984066611590 117309878596341198 184725888526521810) (.w4 109705282533790870 118855920763341274 283102178809937942 141802015607300486)) (.seq (.w4 284926504948535226 215257990600656090 149115928152050214 139545469703884970) (.w4 252418795147166674 64954222868892942 9922282947156762 147567489359877422))) (.seq (.seq (.w4 139122625983618274 257730030037307222 105063883077391066 270147316402817498) (.w4 123083929636505934 147567274605612514 190773198085095706 138560646598168502)) (.seq (.w4 118579015618072422 204988728205840242 126877463769978426 189647928633558838) (.w4 134763049455259126 88737720256895998 136728177297394826 262411607801138846)))) (.seq (.seq (.seq (.w4 35256001667735586 141517366372270082 139404732226146474 139122625983614846) (.w4 146160337825238870 64958054086284994 109850932377259542 257338967856712462)) (.seq (.w4 301813775287911994 136730634028125322 139123587961524150 107490874642599798) (.w4 98312958982424545 203159686446391410 107457399820063082 293231107645312950))) (.seq (.seq (.w4 142645868052842886 65236853188138010 56086004478839854 280000679887570486) (.w4 128431954214454014 107457090424344230 190773219568189946 139123583658690950)) (.seq (.w4 200205332933971830 190808721811250182 132787738040927925 119275779661829950) (.seq (.w4 116042502534796754 71990779431556270 99996861215870706 61717015838659234) (.w4 259171918179797638 9500083319279838 163048535750413530 43700852073105214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55944863168528802 294783884237668354 141516090896097078 150101086282649750) (.w4 139404732215529318 251710048316100478 149960009482571050 42153538681116354)) (.seq (.w4 64954223024084270 136586829928236207 120263617687392470 55945142533034206) (.w4 78724872603194 118856414576969434 228350412519047254 298438819877429170))) (.seq (.seq (.w4 239183672861858854 190770951934644014 204991854873873942 149256657058595794) (.w4 138701023309533354 118579015618203510 146160458073313138 121529465007544003)) (.seq (.w4 273385464005329590 139545809008664178 121812623624179054 149960009482702706) (.w4 283942875768462343 280143728088780122 120544534433174182 117305471809817974)))) (.seq (.seq (.seq (.w4 40606448598060398 139545538555740162 55946499607433082 121812030738735290) (.w4 218918337939969730 139122625983614258 81950178391822166 168008952362370778)) (.seq (.w4 167973871000558557 86629698808777954 120967489985776898 257060757215846542) (.w4 41587938686213266 14714770667673562 139263462283608066 149959476906889142))) (.seq (.seq (.w4 139545680218754930 116040255127261014 121109279587896146 189225262030979766) (.w4 146160432313998342 301955964473904494 121816875368776098 149960043842311874)) (.seq (.w4 138138099115823030 121113819400803587 120967425342636550 149964742535614322) (.seq (.w4 87224719374066051 31177028036267381 81983119638988918 86625807588200670) (.w4 121112243147316966 158966534410144174 25971755525148046 189229406667998754)))))) (.seq (.seq (.seq (.seq (.w4 149256657199766534 251713239332884650 293230248648838442 14707271825296742) (.w4 141520123738522506 56085879956770686 121671808666764030 204988367429505190)) (.seq (.w4 120401228566667651 113794611013031154 251712058261572634 141797342514973994) (.w4 122374924852201802 138138094820461958 104923299214889126 227365043934399518))) (.seq (.seq (.w4 94229445992451470 122374924876056906 271417496939466110 16959728530037702) (.w4 4723654536925238 281123135166939554 4156010201550774 63551890197251558)) (.seq (.w4 55946658564213674 38777428025483450 121676769354647054 139122625983616706) (.w4 258995671000092502 121535748364766426 44550078976825362 150245934029537798)))) (.seq (.seq (.seq (.w4 120691344941715626 71788268687290 139404740807827254 26952940625266150) (.w4 301815282597823566 121108227474132354 138419870422335538 292100663525838682)) (.seq (.w4 139263990493678982 186659711541776214 274230730558475262 116040204658737558) (.w4 138701113444211674 120968121224990574 139123583639298190 48344560992751446))) (.seq (.seq (.w4 243125147344377142 24419554328908186 14288563797956614 120968331700932454) (.w4 14707211695759502 51581623107388418 139545538555740162 212727586557818)) (.seq (.w4 109708078425251950 139263462296323638 301815282597823566 121108227474132354) (.seq (.w4 149960009482570946 14326655948363458 47927314651090297 216392755355127098) (.w4 146019402758554382 53137616818868282 290588912617193478 0))))))))
def a17 : List (Nat × Nat) := [(1831,691536851505724437157702424705376873324668),(1456,648592568678072337),(1193,1094415468510594611905849188509),(2144,9408704247894224003102),(1326,25513206752013783165872545898061010091422234139099550766563344),(816,7084198316873146032158),(1540,8855301925682937454622),(101,7084198316873146040350),(2064,7012865219256625641336821384285821874046249678547737855225197044391084037)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 301815282597830721 114915855171918834 216813859761491346 294776376673503154) (.w4 293230248626029046 121812623364394222 204988367429504886 65935712207343782)) (.seq (.w4 120402246453630138 202457313117671430 116046428147359498 259035003253492954) (.w4 122239375709768086 254242811745733358 121111225140186350 301815282583145666))) (.seq (.seq (.w4 149115928160177538 138841765081714866 146160337796013042 141655965237185902) (.w4 6685174859501502 141520123738522018 211233063899006 69315302575775854)) (.seq (.w4 294776376711908266 65241010640978098 204987869108831802 149960009482702706) (.w4 274232367067472259 149397162635102210 114950893544476814 44545071046788033)))) (.seq (.seq (.seq (.w4 116462546063658382 115762779776552130 150241007624461506 251713235037917354) (.w4 141661230706658602 46514979005735302 139545538555740162 55946499579907962)) (.seq (.w4 120544250884726970 56085879965947466 1768429274202878 138278806548319466) (.w4 121817210376355898 138138094820464322 257347414885240998 150100849922218286))) (.seq (.seq (.w4 120684988407156102 138138090535589570 104782789187576194 40181353988427126) (.w4 88458324049990330 69035472617539894 283941608711198890 40602969674550638)) (.seq (.w4 139404740937842690 55946499618703834 1762914533318842 37366977963695846) (.seq (.w4 84943992832727118 65236380852489570 139263462046893626 204993362485775718) (.w4 138138090506361842 297697273380802726 142218936560978130 116043108143006002)))))) (.seq (.seq (.seq (.seq (.w4 99714797754584426 75368565104905030 138701023309532398 295346567990677358) (.w4 292100663655862206 43699439232943670 139404740937842690 118861302215544178)) (.seq (.w4 150241956861642306 257339319996189178 301815226791567474 139263990493678982) (.w4 150101107750408022 170647724497993779 149117564427504858 251713235037917330))) (.seq (.seq (.w4 149960009482571050 122235119396882527 120406068994835178 173745916474100954) (.w4 122374692913482522 118859489739343966 118579015747575922 141661230706659382)) (.seq (.w4 70572759519166 139404740807827254 88743900612853878 294776376711908266) (.w4 200765705857469710 26952940625268882 149115051976625542 149960009482576258)))) (.seq (.seq (.seq (.w4 274933944457729730 80155666925291634 82969338697944438 138138090509765802) (.w4 21891329228640422 116742547846005306 122377424639823018 203017501517353602)) (.seq (.w4 38781083037009758 200765705780006298 149115953899178350 138982506865299602) (.w4 120968327380409330 4719028856889486 71818314711230 139404740807827254))) (.seq (.seq (.w4 59751978011656310 55946418029922466 300967142488481978 26952940662884158) (.w4 139263990493678982 19677274694684502 119702961296447445 276060283790760038)) (.seq (.w4 114355503673050274 118997843603423246 144045208059448718 224272027564052482) (.seq (.w4 189368971603942994 149679526621151386 149115953897603786 138841765081714834) (.w4 141655965237185902 141520123738521790 292100663573415254 109708078450411102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 774793047377462 26952940625273194 38782388728958342 146162485279661042) (.w4 139404938262809982 139125262973079422 187641021374598998 100282734093206210)) (.seq (.w4 122234178736688526 12456652990913742 85500629186317690 66079126504672522) (.w4 150241003377724770 141655965237185902 109713786377799142 774793047377462))) (.seq (.seq (.w4 26952940625273194 38782388728958342 122518587235965938 204984751050657850) (.w4 139404938384183154 167797035505487742 121112973247973758 182474801679371662)) (.seq (.w4 122514747627865122 118579015627247766 293230248648839222 71943130910054) (.w4 139404740807827254 121817210376357350 19636588610916214 149960009482573506)))) (.seq (.seq (.seq (.w4 121106883104115215 182505553664741542 121248878903101897 122232177386131706) (.w4 202595301826693870 182471623401996766 122098135702899526 239747838384211014)) (.seq (.w4 251712659586221090 120968331700931882 14716282517528718 281123135185290370) (.w4 88739240703102902 55946319224178586 117590421504467130 90567191557508478))) (.seq (.seq (.w4 139123583717805414 280104361659535190 260016862839377158 138701113474487934) (.w4 138138103410528110 170617570575982734 168959033517477126 149256657196749042)) (.seq (.w4 118579015617679206 120685014176959878 138138090509896842 116466324455657638) (.seq (.w4 138982502452764442 119283970074152822 274089357560843570 139263462115185394) (.w4 120685014320352622 149960009482571158 121248543935075059 117305454797066626)))))) (.seq (.seq (.seq (.seq (.w4 73961091473804650 15413866851405038 138279132966096242 293230248642154338) (.w4 121812615021924282 139122741818494838 139544847004274854 66081960059309910)) (.seq (.w4 196545385123220834 138700344576246250 117595120197898094 138138090535587214) (.w4 150104384869794283 170644730878038074 109705694711449406 301952485318003590))) (.seq (.seq (.w4 85781073372056714 301812143039121934 294776376692377702 121816875368776098) (.w4 139404740807823222 138138090535587174 298578259127670466 17248711321917682)) (.seq (.w4 85781073417014670 301812143039121934 43702157774882622 55944863171936674) (.w4 294783884237668354 120967554307923766 149960112623127942 139404732215660722)))) (.seq (.seq (.seq (.w4 146164830350020478 121108163076593347 150097852256949422 56651097777704302) (.w4 117171782430296558 273526300115666910 139263990416215998 141516133853499222)) (.seq (.w4 28647390100824206 250870253200412002 146159564705172258 118579015679280210) (.w4 70817849478510 55946499678215990 214977606532538554 93524517170515230))) (.seq (.seq (.w4 117171782594137494 273526300115666910 139263990416215998 141516133853499222) (.w4 100281139586113678 239612182006271374 120685980494663026 251715253579616314)) (.seq (.w4 14716016210152746 109709130894868482 493854941578806 139404088041210870) (.seq (.w4 93523507984142390 121812615016549782 149960009482702706 252274303886855527) (.w4 82966641489550922 272860928137663587 0 0))))))))
def a18 : List (Nat × Nat) := [(816,46408185854648083941720524474785375271302672212092),(535,68793309617594314090038243766692986909),(1296,8722032888607361401635810310471696),(1456,79173897543710),(857,5172593863205545582828412616531984),(1304,330781304706788862153164904974037666923506682377248908),(1938,5664733687725528000699098368174789658411434000)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 158119369432698257 8381652408933042 240031482380356962 157699987230491886) (.w4 82970189225987470 120686105048191882 122379791067581026 204987680215604210)) (.seq (.w4 56088212267273582 281123135180571390 55946499607430818 139549562787799226) (.w4 56367883220750514 35817710245846766 141519913395099614 149960043842309510))) (.seq (.seq (.w4 63582616521740154 54967126753743397 206963141836737886 72131663007386446) (.w4 155307368299037422 61998405060990130 294355053379782962 218074063427407230)) (.seq (.w4 82544252825831182 273526914296122082 149401212887572206 138982502581211278) (.w4 204985339484114998 293230248623152114 40603214495813566 139545538555740162)))) (.seq (.seq (.seq (.w4 300967142476025722 138138094820461958 111360478022144166 239925899134176070) (.w4 112944886067172521 239890775018114454 278310979789065586 285776418782512210)) (.seq (.w4 55946499680178110 141519398117777594 56086803384700118 120545908759921406) (.w4 251710937211936922 138138090586836266 94229427553669286 122379791067581210))) (.seq (.seq (.w4 139263990416215990 190179145183072086 182435709877420386 101546837457570178) (.w4 249464514633207182 120544255197249694 63546603365800014 146160337796013042)) (.seq (.w4 301961229943379650 24145475114044462 139122724813733910 63582736780824438) (.seq (.w4 109145648215693913 9086516675941158 141520089489153010 139122724647406362) (.w4 172513552767848310 22591766459646845 172196021580007846 280002496643796342)))))) (.seq (.seq (.seq (.seq (.w4 101970372934569366 157138570559688786 27381075794657974 120120634005720922) (.w4 141801740722179438 31877666043924410 139549798901548162 211344607088506)) (.seq (.w4 294776376711913582 218919102427758850 115620165513190214 26952940653449386) (.w4 293652448222580102 204987770533907762 20517065344094066 120263634991386001))) (.seq (.seq (.w4 116046578349052258 122095824999222034 1337236050613826 277749129104392990) (.w4 56365989117239014 257343185618405938 150382587030211890 146019385578032986)) (.seq (.w4 293230248548961494 43699962958122942 139545538555740162 33988341812367226) (.w4 103796206479015942 56086631720748598 9081817982501630 118579015547555202)))) (.seq (.seq (.seq (.w4 204988728205840242 247070169110317563 115620070810386470 18226860027845487) (.w4 120967490015792526 149964742535614322 116041613407982603 102394178671679118)) (.seq (.w4 138700464991833218 35817710395002734 121107248123156446 273390939984042862) (.w4 141797479981582842 6264757522858242 211344883515414 281123135150956654))) (.seq (.seq (.w4 139545538423623046 38922864207269754 121533076925127666 102426283566894962) (.w4 118997126520311189 116466707765073074 101831228793490658 121812537580916662)) (.seq (.w4 86492135271370614 149960009482571122 122091474270851343 138138090506361842) (.seq (.w4 116467303717376166 121534644500498438 141515240503708494 293230248651591830) (.w4 273526300115666910 139263990416215998 153654742224146262 122343602874686317))))))) (.seq (.seq (.seq (.seq (.seq (.w4 153618093233477686 35817710281890670 274235339144370142 63546689000114682) (.w4 774505017311410 300976333700268038 120968198682779758 139264334031949190)) (.seq (.w4 146024092862975866 251715253579616314 149960009482571050 179373483268276403) (.w4 14851780210131346 274234703510572954 118152748766003206 228635186132353114))) (.seq (.seq (.w4 1056581290497630 138982502570201014 118579015761465206 146019720584957810) (.w4 120787982857867322 225818640903110982 119560200957794262 40041424143977738)) (.seq (.w4 138982498285192654 204985339484114998 6266557111278578 11755903294316746) (.w4 141520123738522754 48062189558108030 121817210376357350 138138090508717942)))) (.seq (.seq (.seq (.w4 121210521550524582 93523121450457718 122093501514580674 54255948994125990) (.w4 118579015600382098 122520932290336450 281123135143477426 55946499678080894)) (.seq (.w4 121812615016554682 138138094820458526 84797842711482534 50315161881218454) (.w4 109705063413129606 56087022562772534 139119039564940030 48523825526804342))) (.seq (.seq (.w4 225814603725209933 120968112650781070 281123135150956686 6266557042724734) (.w4 214977602237433034 141515171896560926 139263990303755654 146019359808884902)) (.seq (.w4 187676638437868747 53976531359698322 294354052554885454 256358997980553002) (.seq (.w4 93525431975218558 43417934030638486 150097847849255326 118579015679280210) (.w4 212727855779182 294776376711913582 44974812317811374 141519913290894746)))))) (.seq (.seq (.seq (.seq (.w4 56649830560106462 118861156276570606 150382256291254206 139122703167063394) (.w4 56682055787024214 116038448031927677 293230248621180490 121108858713350534)) (.seq (.w4 1060107578969970 175012132796270155 117449082720294586 52285585630888910) (.w4 138982498285191502 118579015679280210 141802032512699802 141520123738525626))) (.seq (.seq (.w4 53128739138899838 139263462293831686 149960009482571122 141230500146020382) (.w4 240456890141052830 120968112650782282 281123135150956686 122513355985194878)) (.seq (.w4 118861177769885874 139119039564943286 56686599851413366 293375959776562573) (.w4 24843901281964938 120967489975288558 281123135180578958 294776376711909246)))) (.seq (.seq (.seq (.w4 41728856537498878 118155682070069262 121812614871850610 149960043842306078) (.w4 26427919595933562 119560200841008049 52285585630891274 204985339486998678)) (.seq (.w4 6266557111278578 53132724870783178 1059248728899590 149960009482702706) (.w4 83811646151232891 293368941870517650 116461751343320410 294358570894033646))) (.seq (.seq (.w4 115756848320548190 118579015601161802 109706734123947714 44969340803286582) (.w4 118861177665686938 139119039564943286 56686599851413366 216386892820450705)) (.seq (.w4 122093479965035758 293514300624670902 29343807136012298 493854719806698) (.seq (.w4 274230601885615094 146019364084712702 251715253579616314 141801968195013930) (.w4 70817574096282 139404740807827254 53129439104139578 38895622))))))))
def a19 : List (Nat × Nat) := [(1704,1262775918316545846579482337470),(1103,777464128104353062003048439834),(1755,27406345090374109813459896086641555049665433690117),(44,1148497078877020176),(7,79173897543697),(296,388400641561490996042681946382578343728969454402535429)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69315302555459693 139263462296323638 138138090535587202 24843865774194718) (.w4 178530535754894718 99996861199224210 122374916225041918 138697690497877454)) (.seq (.w4 293230248548962158 43699438964247962 139404801067384834 109713786377799142) (.w4 273386284403983926 141797479981584254 293652448222580102 204987770533905570))) (.seq (.seq (.w4 1060107578969970 186127602675391127 54257353422998926 293931840124423514) (.w4 38918466187232054 53128593094287750 55946499820290054 139549562791600314)) (.seq (.w4 121812623487209650 41737626858884982 121110864460061682 149960009482574486) (.w4 119563047410303006 120824742459933866 116462528669877534 184582337990954382)))) (.seq (.seq (.seq (.w4 121109640397130090 146019694825642646 118579015679280210 46513931141587334) (.w4 139404801067384834 292100663573415254 139542493416721794 121812623487209650)) (.seq (.w4 138138094820458526 200343488167645350 283939109147839706 175855161863380578) (.w4 94229428769983514 121530555746028314 119839511126544262 6266557132768338))) (.seq (.seq (.w4 141520123738522754 109708078422888314 218920876410471990 146160470959529562) (.w4 120545908759924670 118579015527243930 149960009482573506 118298046517575710)) (.seq (.w4 237216569342758294 5566086668293406 185425225171537122 121107651884029054) (.seq (.w4 147705353428340110 293656077451202646 273383840293389334 121668832344872922) (.w4 139545809015738518 251715253579616314 141801968195013930 55943342861394310)))))) (.seq (.seq (.seq (.seq (.w4 300967142492676282 139263990303755654 218891164765589334 44971561033863050) (.w4 38917443982659686 139122625983611138 146895619046444886 195840482233357717)) (.seq (.w4 286332084367197266 141236504507810598 286330697288191902 53137586668113998) (.w4 211555094429918 281132047308488706 1059248569516210 139404732217890498))) (.seq (.seq (.w4 118579015761465214 205023912577929074 260014131134797557 231730719306224066) (.w4 31878374861247258 39055518665342978 117590430110653222 130397004567216418)) (.seq (.w4 204993229476008106 118579015539166550 173357977697980274 63827811956760109) (.w4 235814142252746302 94230309140368670 137296491577938398 203440967918882298)))) (.seq (.seq (.seq (.w4 33291431933451574 139404800807600602 117590421570916282 260157140889702198) (.w4 31881492971716694 130397004559876610 118579015539171470 149960009482573506)) (.seq (.w4 220993108768657578 139126130587538278 120123704901177206 118156966451649003) (.w4 76070495999428894 133071137304022350 117305471809821106 212302524953985974))) (.seq (.seq (.w4 27936436660535366 53417000143487778 41453785244958734 138279132958753774) (.w4 193166457061969758 127582199225716598 260154580825871166 31881492971716694)) (.seq (.w4 130397004559876610 118579015539171470 149960009482573506 211885147402768554) (.seq (.w4 231306509700498506 116325742527189322 16537666396035462 145874473252487226) (.w4 3026828839951586 139545473999114074 121949585572695310 293231137761857146))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118579015539166550 173322793325891442 169102043152417691 125897974909832522) (.w4 42573878552626002 32582182553322874 3733733182210070 212449485813907546)) (.seq (.w4 27943454614428898 55952207561163534 265931277667866622 10908162550203870) (.w4 173319206899613750 149115687613957646 139545473998327642 251709309438334322))) (.seq (.seq (.w4 293230536389100034 150100150117928758 149962049591119730 109144797817377599) (.w4 112663419701887710 141515734434520854 293230536405226866 138138090535718710)) (.seq (.w4 300689703719243942 61717479727897926 156574572547214478 65380219370675682) (.w4 257060121352276002 150241587628547802 139265639702139058 117454511573503246)))) (.seq (.seq (.seq (.w4 25970917884363338 116041677893337282 118997787813811378 121949585577023902) (.w4 150101107809521274 230778512170623118 117874688206510161 230462101996115838)) (.seq (.w4 109705862187130902 297309651470584710 139404732215266858 18092448812175230) (.w4 150101107740052874 297452897278959758 14851389362605354 110268811311809518))) (.seq (.seq (.w4 230466139093796418 293230536407321906 149961688817274738 14852020661588138) (.w4 55243078663575423 127582649977734950 158963850176302586 250865563234009826)) (.seq (.w4 56226862230996802 219061441935646426 14849143100872198 149256657050468546) (.seq (.w4 139545473998851942 139265639702141938 293230536389100034 150100150117928758) (.w4 149962049591119730 236232758804057354 134898697237759878 123921679982593710)))))) (.seq (.seq (.seq (.seq (.w4 110696560815836870 177401990053959410 92399407481031822 65374644305331910) (.w4 91973655947971470 210053744449226302 277894509692915834 139685562954095150)) (.seq (.w4 149397428898566282 138982489695260814 137012194963951546 33144041541804294) (.w4 2607240615363926 117027450091929690 194010718763680630 293230536292369122))) (.seq (.seq (.w4 137435008544736142 251710683811741986 204988732511817002 256741315669856114) (.w4 292241843504611330 27233187306213630 193166426986846598 150101107740053366)) (.seq (.w4 117449649672495246 70301122340360447 165440857395792658 226807484311996478) (.w4 204706793633816294 153059481117593250 55240256781615990 139545461113556918)))) (.seq (.seq (.seq (.w4 137008256428742002 11047955222307078 211203111584654 130393834992505254) (.w4 121952652404269198 150100746970928834 238905727438393510 127582113127268558)) (.seq (.w4 235814580499582238 193165821512060854 117454382718324598 139123583666687806) (.w4 43705042894950230 269160448641794466 138418925697834114 139265639699648358))) (.seq (.seq (.w4 150100712754712186 117450010448826226 56230370072038706 101543049442433326) (.w4 260156835801925962 211202871725334 18088995778138534 251709309581725306)) (.seq (.w4 112664678278827402 297452862917511970 204990046761717034 138138094830686374) (.seq (.w4 27374272775358795 260159167915167482 158962999541694554 121949585673624562) (.w4 204988346098191994 159002423184265386 0 0))))))))
def a20 : List (Nat × Nat) := [(64,520009948488406567042232375454846119583775),(1456,9664782415),(1658,7748756968833064347292975680176133),(1231,648592571899953217),(230,10507545998845481405804416822943792),(1503,1282582954701779759294331756592),(2100,5071199159044325658885452763357319),(221,41543141776809738640982488502573072399),(1129,5313270348451641024517)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204109394874666837 131807179872868178 137012186323160922 149960009482571946) (.w4 235807674183096251 127583208360578554 915173924741202 193450199760574950)) (.seq (.w4 39901386590326586 156431425666221614 42299730593914082 4855780514268046) (.w4 100275466895687770 137294421572258946 138560281526210486 117590421570916198))) (.seq (.seq (.w4 121949585797611810 137433776165949238 204988131099480486 139127955943395494) (.w4 1485681953705814 1900409215065030 70375187094982 31878018247623890)) (.seq (.w4 163890491139363222 138419539741704886 117590421520453478 18088385998029090) (.w4 149962049583910282 138138090669019306 202175304404013478 32019069428638054)))) (.seq (.seq (.seq (.w4 211598820194976082 129135551423254590 118158143301683262 131803765464828314) (.w4 138982498275102554 293230536385960946 139123124224593718 139264325449880946)) (.seq (.w4 156537538224000854 187817775373159554 138556153952403530 99716060399734630) (.w4 139265639842384710 55946319230078774 134900776057118978 158963738343316262))) (.seq (.seq (.w4 130393835141533506 118579015497883790 150100746970926474 123886483934351526) (.w4 65380781936805714 56228185055759006 257062341855480090 25969908557881050)) (.seq (.w4 32448020692012318 20618495203940434 118856156913532934 86632997473289782) (.seq (.w4 278310649045650986 137435008567283450 138701349725867958 139545473998851946) (.w4 10207717955801018 130397004567223282 139127955943395494 204987770576506710)))))) (.seq (.seq (.seq (.seq (.w4 141093620797444519 139541672861964250 141129050059378518 140955610443355489) (.w4 25832399834416386 256781756029927426 146441619520034654 32018790115122402)) (.seq (.w4 141089338520567898 158964657558589566 117586482922856710 139545469703360346) (.w4 293230536385960946 138138090586836362 198334618063278250 138982502482772422))) (.seq (.seq (.w4 44728285617917814 210479929672799997 138701023411766518 130396901705584510) (.w4 149960374538805390 43699438961360954 146441619627900930 204988371625775230)) (.seq (.w4 44723552564219762 44684674408453981 121957982345695102 150100746970928834) (.w4 84802158984925350 56232772070737886 56086880623724574 256502419919277878)))) (.seq (.seq (.seq (.w4 118854185494321710 149397162589750518 141801968222408846 10207610531419506) (.w4 204988732500807538 117447019990847654 134904705918376922 56086120456986766)) (.seq (.w4 139123326048476282 273526300115666910 149961688817274162 150382221947769002) (.w4 135746678503146755 110272067921183010 141797338367067714 150101107809523058))) (.seq (.seq (.w4 265325838603063158 251713217778877822 149960009482571050 43284282067750806) (.w4 118579015615972870 204987873651789434 149960374553874290 51976396103943470)) (.seq (.w4 45107900719366962 18093844681920250 140390113685737586 138279163031391538) (.seq (.w4 204988367429635954 44685773933841750 53976484151726147 250868758696103178) (.w4 17807314634083054 114354893786382822 137297354929802018 118579015618334586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10207610515295866 56086120409795926 56368729291299962 280280415372910318) (.w4 256775549692477858 134901106908531998 56226789352738674 193166530201979618)) (.seq (.w4 139264325449881282 293230875717996374 117454544830041406 254950820028419626) (.w4 138698433350538830 130396901705584502 10207610515300494 204988732500807538))) (.seq (.seq (.w4 49789492242616486 54254862286521629 130396901705584438 139125262972690574) (.w4 46659053817237334 49753915885847798 56085879876423418 118156957642202234)) (.seq (.w4 138419565504436782 139549562816496926 193166530083623090 139264325449881282) (.w4 200765919499358038 10207610540724366 204988732500807538 79166938699632806)))) (.seq (.seq (.seq (.w4 74521043665489494 131808601511630034 117446329560403278 8938022602086282) (.w4 125891575453912278 117164446584608334 353250433762694 68475348647478258)) (.seq (.w4 256777538286324010 56367071472062586 280287051143644730 148977827880705774) (.w4 138419909109157814 251713256513408870 121957982345694506 135745557568753598))) (.seq (.seq (.w4 150100746970923298 44685774042633922 29350214396383298 137013578014196198) (.w4 138560607811999486 118579015618072422 135745029380968058 150100746970923298)) (.seq (.w4 273382667906651842 233696216719721283 139263977467876942 121949323843276410) (.seq (.w4 118579015628166850 233734360202415986 210054886885757513 41313705084651006) (.w4 139545473998851938 10207610512153586 121949555634798930 150101107809521274)))))) (.seq (.seq (.seq (.seq (.w4 237674649100034190 110411061516503341 137148877963988174 138841765003068526) (.w4 125893259004550130 149960374553874290 159245647239874843 81984339563714702)) (.seq (.w4 198370290956308166 6685479561664234 138982489777569794 33147344392228730) (.w4 117168428010898918 250305873089989394 114357552363143654 130393573064380214))) (.seq (.seq (.w4 118579015617552526 82968977783721354 40747344944762686 138138090405433106) (.w4 250341383890604202 221735974043853065 299282944174916330 105065901720800546)) (.seq (.w4 275213874370382906 31173836979379930 114351741405037370 260160379145882618) (.seq (.w4 99718143600034278 125889973437009718 29347659896916334 69456181811808734) (.w4 138701023308353462 130396901705584494 141797342516158606 10207610531419506))))) (.seq (.seq (.seq (.w4 204988732500807538 40743865806557350 136976053962608706 144051139503920006) (.w4 125895462221191666 149115262487299814 251713230742818962 121957982345694506)) (.seq (.w4 3170839072673554 273245186118452358 150240560963979822 149962049642368954) (.w4 144084219343868074 125896815290945341 56368286899967314 29350086434819894))) (.seq (.seq (.w4 144048347655636054 92960463535147518 150240560963979822 118579015617548130) (.w4 141656003891891834 10207610531419506 204988732500807538 40743599627505830)) (.seq (.w4 177688716674702938 260159301010263266 119280654481424870 251713239332884622) (.seq (.w4 121957982345694506 65233537473904730 108580958740613042 10207610480827994) (.w4 29379846313674470 0 0 0))))))))
def a21 : List (Nat × Nat) := [(72,9664782401),(317,2341950980130594927),(113,8892384588654810554492),(1040,2341950980130594923),(327,19185694779742400536680),(1426,15274746352483154583582),(1942,2342000458757890175),(1660,12987156420463424413725),(766,19186478429717667045503),(208,1752573445946912915802836314607001652517265769587625660930423920328709)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65515021032162113 71702345224050 56233107120921730 141656600719722306) (.w4 150101107809523058 138138069057474422 43563610816415783 245939819748589838)) (.seq (.w4 137009351566235390 256775549687105574 65374279439289630 138419539734629370) (.w4 139545473998589794 293230536385960946 193166525781839242 139264325449881282))) (.seq (.seq (.w4 44685576337428310 28787831224504386 148415620726069234 46093183163373310) (.w4 139545452523622198 293230536385960946 44684249191484810 204987444007604290)) (.seq (.w4 150101107747262322 215680929148601631 215719643866271578 80997132633840129) (.w4 137151240107398318 53977016770960606 43987047260429754 214837045137572266)))) (.seq (.seq (.seq (.w4 139265639700172942 10207610674810490 107879401686893814 127582065847635262) (.w4 123919648524402942 121952652404261146 149960009482573506 74949121752928426)) (.seq (.w4 135745548927962350 150100746970923298 16220454160373442 229898237045703010) (.w4 2049642266959074 134898246256099418 204987873387023354 139122625983615146))) (.seq (.seq (.w4 41592469876576086 281835932466840803 131804598571960702 14989884703048186) (.w4 9503673969083550 130396901705580798 193166525765853326 139119318750793590)) (.seq (.w4 149962049602260822 41624519037485394 103801029617323837 72981499537460730) (.seq (.w4 167838047208279318 127578578370892306 138419539741708438 135745557568753594) (.w4 40743599517532450 129130199690186046 17103627166745082 139127955925044618)))))) (.seq (.seq (.seq (.seq (.w4 204988728216981334 104040234692183326 164738193019440106 231306251902848826) (.w4 1478935508099234 17807314634083146 251713217837335014 121957982345694506)) (.seq (.w4 33147344271773458 107879401592128998 46094570531786610 149962049642372698) (.w4 17842692289138858 62420428470819389 93521772609084998 103937815657521366))) (.seq (.seq (.w4 137293090102255338 39055535908133294 229897790411705558 193166422704852642) (.w4 120119757822824310 44685773933838394 119278313599213146 118579015730660638)) (.seq (.w4 138697338089966870 204987873381650274 149960374553874290 43705042855756958) (.w4 12461858346828194 17804561548116786 107879401593441598 138982502482776130)))) (.seq (.seq (.seq (.w4 204988131206696822 139127955943395494 53977011197808470 175573381991176822) (.w4 118150841646518942 94230944931053570 118856870043258034 118997839352106490)) (.seq (.w4 179234674131010242 28781196631020538 138982502569938870 135745557568753598) (.w4 43840889425166626 251713252121581566 130397004566301994 293231137710610114))) (.seq (.seq (.w4 138138103482224498 119276385033454746 198373116951565307 139263986136978610) (.w4 150101107809521274 14852020661461134 189332383762154718 184295936541134030)) (.seq (.w4 118292734560502030 138701349725868934 121952652404264810 139126203466452754) (.seq (.w4 277887886657915962 193166525784067358 139264325449881282 922414183845718) (.w4 237213129151814882 269026123725864962 95073540073522678 157282623702370974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 219064457022737694 179936995749462374 138701019014434742 139265639702138750) (.w4 6825946457771350 35402073282249746 251713252130226182 130397004566301994)) (.seq (.w4 293231137710610114 156113238401683314 125898808117495514 9925577106066986) (.w4 225115288531435790 269448374644706590 146300903418566622 54255360672078134))) (.seq (.seq (.w4 17106204057866038 139404715035266906 130396901705584510 139125262972690574) (.w4 14852381448933206 44684159033869294 260158923238184963 240168543209062466)) (.seq (.w4 54254862459405274 251713256512753506 121957982345694506 150100746970928834) (.w4 44684159033872550 118860953453041666 150101107729569630 210512313847844722)))) (.seq (.seq (.seq (.w4 141513771638136605 281518307700838550 118855912233962782 281584745467285370) (.w4 256353625138594245 298582237391031802 98025651424921150 235813489571989050)) (.seq (.w4 141515438008770370 251713235037917362 121957982345694506 139265639702269882) (.w4 74521863736459458 10207610606915382 138138090597322402 85539464307478698))) (.seq (.seq (.w4 116045882593444293 293230536551110494 137010219139140950 131800969356318838) (.w4 219060509925382146 118153891165441914 138416683449779134 256495784167671838)) (.seq (.w4 89442919556782638 98025376544918250 204990046764211806 138138094830686374) (.seq (.w4 66928854496022706 231724418536513618 252980928865963838 201049160852245818) (.w4 134904705918370154 70864325530945898 214978744781047358 56086880758337882)))))) (.seq (.seq (.seq (.seq (.w4 235813489571990814 150382556964655030 130397541550198618 139265639702274190) (.w4 216103725488473022 139401845868266478 135748031417616454 8943429850562850)) (.seq (.w4 150102787064400254 138138090506361842 114354888349290662 118290995121819454) (.w4 56231865833557050 277890012652830878 118155093772799738 281552030771513706))) (.seq (.seq (.w4 8938142733765394 220328719240333694 41453785444322978 33706836799980562) (.w4 149397162520412166 139545473998327950 141656003729234930 10207610531419506)) (.seq (.w4 204988732500807538 8942964839256230 201893607258787322 137292866688977690) (.w4 139265639680646130 135745029380968058 44688346689110306 139123583666689730)))) (.seq (.seq (.seq (.w4 118156957642195134 201927327057120562 198514412804312513 118434219355083686) (.w4 199076336371305750 113651704545221282 201049822277209910 138701023309529342)) (.seq (.w4 293230536385960946 98730069043776906 3174738945575814 139407167332746374) (.w4 256775549658009470 201892151256747294 280984115738512502 116323861444104342))) (.seq (.seq (.w4 135743921020668754 139265639702135074 150102786992443202 40782902890926246) (.w4 127587649540263417 118579015676396678 65513487755447690 280984115740347454)) (.seq (.w4 116323861444104342 118156957642195134 10207610481476022 137434407429017530) (.seq (.w4 149960374616130806 138138069031784306 137289980550351991 177829463853829626) (.w4 14710492895191250 82544248464935686 92511362 0))))))))
def a22 : List (Nat × Nat) := [(1532,10547169944936379211701278072070149),(106,10921557956462694686823),(1896,162608935309245933522313262),(317,9664782463),(705,562289693553995162797083805180603472322880857381739528104688914070180798746620771867079819269)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108158480027944989 101969432171973118 116322147627638578 130397507200422038) (.w4 141797342516158606 10207610531419506 150102786992443202 118857024556044454)) (.seq (.w4 298155966304518583 212822074919822 118153302870269658 9507058500043506) (.w4 118579015617548214 10207610581618618 269160968359710530 130397004680069558))) (.seq (.seq (.w4 293231137710610114 219172029845933938 239891230084630042 115615874829982946) (.w4 95633118454158922 251713256642381374 10207610533645610 130397004566302002)) (.seq (.w4 44688346847584398 149962049642368882 141515760181383338 116046062939310751) (.w4 14715006953783322 256775553946812506 82826930437429330 138419638648770042)))) (.seq (.seq (.seq (.w4 139545473998851942 10207610512153586 17103231976673090 121953283544391138) (.w4 150101107809521274 281021795513475214 14708401313355269 73901462847574)) (.seq (.w4 265931883138192662 89440381182478638 94229196722736174 138701023298391990) (.w4 141655900774010734 269160968428787058 130397004680069558 44688346693574798))) (.seq (.seq (.w4 135749882548783414 150100746970923298 152597146255955650 65802547792643814) (.w4 213835736481882 168962039989996594 138560612237511966 293230536405487482)) (.seq (.w4 112942304954748210 193165254383570754 280986585319280502 125889973253639954) (.w4 150102787064400174 138138090506361842 202595794622320806 10207610531419506))))) (.seq (.seq (.seq (.seq (.w4 150102786992443202 202631014499553446 55384142375620409 34698111195222790) (.w4 221736377776674430 66361297157688770 88315477791153222 89019822293583418)) (.seq (.w4 277894509488966190 82687116265850598 280986585347197238 138560277231112118) (.w4 118579015618203494 10207610581618618 17103231976673090 121953283544391138))) (.seq (.seq (.w4 150101107809521274 281021795513475214 120265408688885289 88738566380519450) (.w4 148412919337523026 198374658997293182 222014828853265974 16404032747930846)) (.seq (.w4 70375187349514 3025952639877214 138701023298391990 193165821512060782) (.w4 17099916346724214 204988131088338314 139127955943395494 80718787521384278)))) (.seq (.seq (.seq (.w4 41306815957112658 14707520652247046 287741855857185486 89018550950892998) (.w4 277894569618507318 9925834892713470 150382325005091086 141656540619149154)) (.seq (.w4 137430468890531186 260153275260929270 118861383943913938 251717946609304038) (.w4 139260215277194538 138138090586836362 277010095279378602 65798184118984990))) (.seq (.seq (.w4 56086618613418542 202594786418297734 298158689234915126 260153275260931290) (.w4 141520119569121746 118579015617548130 10207610581618618 17103231976673090)) (.seq (.w4 121953283544391138 150101107809521274 281021795513475214 85783392548755317) (.seq (.w4 269160968579779850 118579015618068918 135745029380968058 204985515569643810) (.w4 138138090535588010 8937352545862071 85782112758996450 118579015618071818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135745029380968058 204985515569643810 138138090535588010 115340726239136135) (.w4 218776634071520906 134896884736267542 260154121253486682 116319562239777946)) (.seq (.w4 130397537255624550 137430468890534030 82549733248140534 70865644235982402) (.w4 141801366878225982 8941419812820338 150102787064401450 138138090506361842))) (.seq (.seq (.w4 143346733840961702 93525217267228830 213150506097249418 137009003816229502) (.w4 119137391410749158 131802867794648182 138419870454455450 130397541550460770)) (.seq (.w4 10207610533650574 73115743024779074 59890997751776826 56368729270060826) (.w4 56226789245787886 141793490071653090 8941419812820338 150102787064401450)))) (.seq (.seq (.seq (.w4 138138090506361842 101827752978911398 17100165451159182 137433879241231994) (.w4 56086120424998134 141512015059819642 204990046764207986 138138094830686374)) (.seq (.w4 238480440892228071 298578698379398650 82546065508208882 118150833079517670) (.w4 141512015059819642 118579015627378830 141796741380247162 10207610531419506))) (.seq (.seq (.w4 150102786992443202 85783714792542374 238480440892228023 152638918001888762) (.w4 118150833144399678 141518740997873778 118579015627378830 141796741380247162)) (.seq (.w4 10207610531419506 150102786992443202 85783714792542374 292280107271916782) (.seq (.w4 179655245795368445 3167042554370438 256775553946812474 138419909080062034) (.w4 118579015618334586 293230536405226866 137430468890529162 149960374616130806)))))) (.seq (.seq (.seq (.seq (.w4 15414309188996978 179695506867948758 137293059980596421 169383037061238022) (.w4 260160263162233186 2040790231614682 219065736793096194 139404723625332574)) (.seq (.w4 130396901705584510 10207610515300494 85783744769363778 118856337246063854) (.w4 56226943815721074 141656600786575066 150101107809523058 257725589030113142))) (.seq (.seq (.w4 118997736422313042 185845182790442854 137010051621913562 46654934999433678) (.w4 138560616404681174 121952652404264814 15414309101965122 55946357916896514)) (.seq (.w4 56508500385275534 64532723542985270 277887886657917070 193166525784069106) (.w4 148551036880620758 66076313273438342 292245021679226642 12458817639878518)))) (.seq (.seq (.seq (.w4 150101107809521274 148869293947822222 137293059980596421 169383037061238022) (.w4 148829900392039646 138982502549487970 44688346861473402 118853279323457926)) (.seq (.w4 56226943815721074 141656600786575066 135743324135560562 150100746970923298) (.w4 109109056195729090 137292866679933558 137011885759595734 71989499547815970))) (.seq (.seq (.w4 75931897348033362 149394860378230658 135750256204517518 139120371019350306) (.w4 118853279323457926 56227987478093938 141656600786575066 150101107809523058)) (.seq (.w4 297835773211381622 638466230129358 221736377739320914 25126278150426050) (.seq (.w4 2044535649403150 277887886655293250 150241587518051314 251713252227616910) (.w4 121957982345694506 135745557568753594 204985515569643810 117203389142732970))))))))
def a23 : List (Nat × Nat) := [(679,4766906056146147196550228636311599),(609,12818972807),(1830,8633787874411091984431),(109,11812339847),(2076,128653531938951),(832,393708458803355367969105625093)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 15414309169467221 117208062038183126 3167051094888245 263390220194611542) (.w4 138701023298394510 116469220299837302 9503356131934646 251713578697035146)) (.seq (.w4 149960009482571050 193167728370686351 204985515569647478 138138090535588010) (.w4 34693481220445211 142642055223251994 137294868180568858 110134109081764586))) (.seq (.seq (.w4 277894569618507318 141661230715440414 117168076041161966 139265639611830082) (.w4 221732383284596662 10207610463522242 150100253037363470 149960039528209394)) (.seq (.w4 292245021798373058 74943771386218947 146299301624226070 135743332711209118) (.w4 118853279323455778 121952875516993650 118579015628166850 66397486547930994)))) (.seq (.seq (.seq (.w4 43705782639728133 74833516757410 219065737064677382 138982502570200926) (.w4 130397541551116150 129130199765033102 135741777945233490 138138090586833186)) (.seq (.w4 160341869938938022 111393934880345294 235532388027400202 118156120158312846) (.w4 101544385038719058 139545770349759646 10207610674810490 118853279323457926))) (.seq (.seq (.w4 117168076041166962 139265639611830082 121952875516989366 118579015628166850) (.w4 66362302175842162 210053409506626719 265923851690640950 82964751533277202)) (.seq (.w4 3025956934716554 113652533573914430 138560281517950814 139265639699648358) (.seq (.w4 10207610674810490 116462889438220098 9503356149891510 150102787064401402) (.w4 138138090506361842 117311977649311910 226800607948381470 9501805663815750)))))) (.seq (.seq (.seq (.seq (.w4 138701019006307834 139265639680646130 135745029380968058 116461635394142498) (.w4 117168076054135222 149960009482573506 109994874005721258 66082377805268798)) (.seq (.w4 134905801165309658 150382591292935426 10207610531419506 150102786992443202) (.w4 117203359067869350 112944886067170333 269163807380541246 235814142363502142))) (.seq (.seq (.w4 137438650756698042 141515794591319286 139119318750791986 149962049602260822) (.w4 3027473293936947 922655854234930 121952652404264798 117167852458020078)) (.seq (.w4 150100746970928834 175571246158549158 775733406139538 3166707445858310) (.w4 34698111061790826 74522757217067110 138701023170334370 293230536405356406)))) (.seq (.seq (.seq (.w4 15414309069852434 121952609338982654 118579015628166850 3206354276388722) (.w4 34698111035973097 74523611915553886 149115928143008026 130397515780525914)) (.seq (.w4 137430468890534030 15414309140235510 251712719631483134 117167577828102018) (.w4 73258108483734834 118157601939590258 204990046764076982 138138094830686374))) (.seq (.seq (.w4 277887044980219611 3170199190179578 8937300917947602 204987873487818282) (.w4 139122625983615146 3412981942783830 261142672609445178 118579015617413146)) (.seq (.w4 127582255056359034 139119103993253122 149962049602260822 133070643353780251) (.seq (.w4 26251727076002402 238622101823756590 272261299050712826 146301131269275734) (.w4 137290478792937582 73964828080414822 918816169986118 127578805927480826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137430627786362114 121949345171440886 141517800341048954 138701023298392234) (.w4 118579015761465206 205023912577929074 133069350456333153 117305484695113490)) (.seq (.w4 150101107740055234 80048662142066830 212725579085060385 98453138269736770) (.w4 251711087489649542 129130972852718890 139123188474776354 149960250051073730))) (.seq (.seq (.w4 244852261006282922 116039392978475313 280287751113346354 137015416061631878) (.w4 270427640089481022 139545443936436958 146300237889732846 193166530076806818)) (.seq (.w4 139264325449879606 134869952178360150 72956468205138 138419638634749346) (.w4 131804276589134062 149961688817274738 265962884259582122 108020203568569721)))) (.seq (.seq (.seq (.w4 134901072493087938 203016058283689534 56086880663705170 256502419994771650) (.w4 118852811063761454 291122261388361866 109709886610017730 135749422911522434)) (.seq (.w4 150241587517398534 115057133844893874 251709253581608642 139123029612367146) (.w4 149960250051071934 270466483886952618 116042240339935633 134899114012513162))) (.seq (.seq (.w4 235813489340646970 221738778519738774 109709886610017730 74387877988599426) (.w4 293230798397706166 141797041891120834 238765338865112434 118579015496179206)) (.seq (.w4 139123583662887082 43281722365808470 119137391409696566 131804882134307178) (.seq (.w4 235813489369483294 141797265224961330 139264325449880946 117031417589763926) (.w4 129135843249295162 162061496390324022 72758940735442 134058704788981306)))))) (.seq (.seq (.seq (.seq (.w4 235813489330949954 230461221358469910 11048255956782386 5277662381416778) (.w4 135742095867714298 270434370414644674 146302514110730174 141516000707940462)) (.seq (.w4 138982498275102890 8380136284163958 138138090506361842 200624297339490470) (.w4 69316226036729758 133075410829116982 108016810463661842 273104736292637282))) (.seq (.seq (.w4 260300223261116474 134901072461107134 221033343187360206 150241815222095522) (.w4 138419909109813398 139545469703884642 35254743171408014 33285414588186970)) (.seq (.w4 203019962346569742 214977597942333638 138841056413028470 139122625983611118) (.seq (.w4 33323816007700646 156858104867262217 135499232554061990 301953988710305581) (.w4 139263990442428442 72835808893964118 149397630697541386 138138090534801574))))) (.seq (.seq (.seq (.w4 134759433024999179 135469047462301490 177118560851397858 34270899158325930) (.w4 139263986136976702 139122625983619214 252101432446226262 179372667052821642)) (.seq (.w4 56088066090798894 150382582663422342 252170610400759666 179373036396677121) (.w4 149960353077464822 138138094820462734 85641869262228471 109710028408033094))) (.seq (.seq (.w4 107743543400400438 138138090535587766 136875121031025347 149960112589573970) (.w4 252135426028670834 137996597121553091 138138090535587618 101831074113556259)) (.seq (.w4 70869148750386830 141801366878225982 118998702639614966 252135344402661778) (.seq (.w4 138701384086392758 293230772628295534 70722299538611199 135040208075948798) (.w4 139123583653449510 134300907686530934 245841125813326770 0))))))))
def a24 : List (Nat × Nat) := [(1456,1179783),(568,1109251705633181971959014465565),(1889,10912414264817479880119380242325533),(1053,40804567217765461734449181),(236,334271014315902276951785857053),(518,130271202922445302861365327),(962,8721871937360823845334393408667694),(1258,26717601043745694020253747178147897971721691347290001567498285),(765,71451177293020894566004405206660890670),(1200,191583502366829847927409999259959300606987311321137198),(968,77682855464284596177076288),(1791,1839169765801838913282510686359008942811372128793000263725),(502,345766765201684436416798571179055434383406),(1746,113542618141441396101450402921104500909919715211669704850997604106614308847688)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 120263682132220745 149256682827616430 120123661951242418 79870970799492283) (.w4 133493006038403958 139123596551459722 204986932912918358 275355273356151995)) (.seq (.w4 120263656356781262 136166816631823942 256353766814452922 149397428912852194) (.w4 138701375495803046 293230772628295534 56373732941958442 56226789245787886))) (.seq (.seq (.w4 118857136350366434 47925264903934130 279860165750097354 85922824483311390) (.w4 138138090535587766 135151714918796630 133633902455623994 87611687190208586)) (.seq (.w4 134619537443065530 94930934255918866 142501081442355798 109707786406662118) (.w4 56368072155138950 278591565501108714 274235455083323594 141801448665842430)))) (.seq (.seq (.seq (.w4 149960378851987386 115056515369996458 240453578821015234 138140525684264278) (.w4 133914123473684215 139263990442561702 143771677738635094 139405067310276682)) (.seq (.w4 109817528188997462 88601350730878006 29207764162382054 14147749105567934) (.w4 114351797194919138 134760317828009666 139263986136975094 493043025911950))) (.seq (.seq (.w4 35536226596750326 251710185611794398 117309272961387818 138140525684267698) (.w4 280425216107382519 89723501304024242 56088061837380318 70722501374583174)) (.seq (.w4 177125823640962302 150382582735245238 35817710243483506 35676968374174126) (.seq (.w4 218920790366427102 177157529201609990 120264334983106945 108023351832284206) (.w4 274228041926247990 132789967174181050 74102425945444126 141516949826897994)))))) (.seq (.seq (.seq (.seq (.w4 139122625983614838 35817710304694438 214977602237433142 117311377476489082) (.w4 158084478066694834 132083178686317806 109710243216428710 294777523466602038)) (.seq (.w4 252557432328752782 26248634769936030 218924501199028958 46940202368435122) (.w4 203019962346569742 214977597942333638 138841056413028470 139122625983611118))) (.seq (.seq (.w4 33323816007700646 128427564551047069 131944691737237062 149397390234422926) (.w4 116464487254003878 161324347955021746 204987663058276330 178247475820269531)) (.seq (.w4 44266060142184810 135462038119582554 131101327754337398 102670989252298718) (.w4 257340204759457374 276206316987548414 149960353082185806 139123596551590030)))) (.seq (.seq (.seq (.w4 141796573876522838 68578343124012302 129128760929358018 17945737263257158) (.w4 137016060378549246 148974632392003322 138982498285981846 492952853876598)) (.seq (.w4 6972701351150582 115481669791186954 118579015496175466 116464504443965298) (.w4 141660616500773810 138138099125784694 265967664676114063 88603151425151073))) (.seq (.seq (.w4 129270516307397466 44405265483105850 26959082399662590 135323169034019206) (.w4 131101005652627270 150100850029822698 42435881161920690 40885329141892406)) (.seq (.w4 352056510846546 138841056483410930 139122625983611118 141660616542851238) (.seq (.w4 138138099125784694 67346236187675918 265925191551488574 131138410425945326) (.w4 112950735756791621 138138090506361842 204986207038541990 137574401833869411))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138138090535587494 26952940660138374 131383885078892359 149959459868839690) (.w4 301955869840183154 132365263556742487 7251646555424774 116042373575148482)) (.seq (.w4 137571940733228498 26959082419981158 141518225399161222 138701375495671958) (.w4 139122625983614830 137609607694716758 137576012511253073 164315375021265514))) (.seq (.seq (.w4 265925191551487022 13165210910789470 46937247330927022 53270387063717902) (.w4 352056510846546 138841056483410930 139122625983611118 33287970210648230)) (.seq (.w4 150241793699290706 135707165878587258 150101107746210310 256181595531841394) (.w4 69176145640362182 108019645209448678 134619563112733838 18226052390651118)))) (.seq (.seq (.seq (.w4 150382565554193358 118579015761465198 204988728205840242 69315302644190446) (.w4 282355907891235574 134196203851417818 248057569381391502 135886071664673270)) (.seq (.w4 68049588602602702 277190336796493366 146162562735874234 141801353933819702) (.w4 149397428898566074 293230815588454570 46937247406823106 203019962346569742))) (.seq (.seq (.w4 214977597942333638 138841056413028470 139122625983611118 116464487253610662) (.w4 173745361114596274 55944863261199410 145176274957961142 108024382601498650)) (.seq (.w4 149960353089130478 145208435633885354 102670701542314481 145179075149629918) (.seq (.w4 196540703623416030 84800510816750818 179373865520793910 218917719351692594) (.w4 131664084452708142 149397428810487154 138982859063234702 35676968344555382)))))) (.seq (.seq (.seq (.seq (.w4 352056510846546 139405007164212210 251709253603364050 138701371191397674) (.w4 15165480238518102 178389329989014073 73116486066178050 143765055951799942)) (.seq (.w4 273109452268314030 149115928160178102 293230811282608306 118857054613870274) (.w4 150101107798513742 274828620175445878 166710815858167593 183877125627776446))) (.seq (.seq (.w4 92538169452202454 56086979435629034 97745404793260526 168958719980276786) (.w4 145036349139519030 72978759431032854 274794324833541738 117588703483071666)) (.seq (.w4 251717946627920046 35536226585218346 131663560471025630 118857054618586870) (.seq (.w4 150101107798513742 289251971832680310 286755254679046338 17670124788584158) (.w4 136727657533738766 150102426296192758 6972701351153526 148273504577978378))))) (.seq (.seq (.seq (.w4 8378117649928058 149960039528209394 33287970210123622 47922705176560046) (.w4 77902281124578110 38918066872582974 80012932306504866 81701747836650206)) (.seq (.w4 250866774417932474 272681115098483918 78463990968159166 278597685829764666) (.w4 141514841150398674 150101086282911918 138701031948488882 109708039794003262))) (.seq (.seq (.w4 255794733873565658 67909349406083614 115622102358364734 141801164975572878) (.w4 139126688796052690 295657897312063318 257342597078130521 136167709960903562)) (.seq (.w4 68051590057369810 141519689998861954 115622102576861354 8378117649929866) (.seq (.w4 149960039528209394 141796573732081510 137296989895565523 118579015628164894) (.w4 136203280772173682 141520046523752189 2891 0))))))))
def a25 : List (Nat × Nat) := [(559,505137873709841085572582531126),(236,40804567042125076266999837),(1014,1801570156834848903),(816,46408185854647917443454754046210995044343822213244),(1889,10912443980517870352327374757158941),(973,8855301920731309678637),(107,72540530203126910312243229),(1372,61660197826595247739887645),(207,7748509380825207320786388923113503),(2100,2341865722489469810462494928756074180703055465576321507357),(967,76169411005175300012367901),(722,91389495909372313225182483513634799751)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 29170948789308233 38778398701326438 136307730079616730 6549423571012954) (.seq (.w4 56373685692860686 142500862441229130 109712678409015270 70588893515941506) (.w4 295622678521121162 115619357959458958 8378117649929866 149960039528209394))) (.seq (.w4 119278575595229030 295660534367195070 272681312572743513 142498783628953482) (.seq (.w4 55951653631233230 93523357553988074 294783128537996170 132223658672987818) (.w4 141520566242581986 115061845424541866 138841056472272086 139122625983611118)))) (.seq (.seq (.w4 116464487253610662 295660534367195070 60167657903037553 275356411472054182) (.seq (.w4 266347769255892722 69316032757697466 128706295032645530 100277167754907350) (.w4 295345472892371446 135328090887757510 295623211141893782 149397428898566282))) (.seq (.w4 138982859063234706 203019962421026958 251709253603364050 138701371191397674) (.seq (.w4 141655922122886998 149012071500943294 133630930244277137 123504969548368246) (.w4 138841760797495222 123541279096901490 138556742336713617 35964330654535530))))) (.seq (.seq (.seq (.w4 138982498303410502 138138090506361842 77304295056150694 88598455964470210) (.seq (.w4 117023932405715890 22451729129607010 175998403319635522 70867044250880362) (.w4 78463990968158238 98025380826121790 261704467265035386 149397428898567094))) (.seq (.w4 138138090535719058 117589811613338922 257482582945499610 142501077362083738) (.seq (.w4 67347438748767554 58621521362358846 91132100089678726 141796556563617474) (.w4 131383816359415007 164313073016966366 55944974889454638 148974220116951578)))) (.seq (.seq (.w4 119280916355685970 203014842820788654 6968131323106898 12174383340257506) (.seq (.w4 492591946727742 214977602270069738 138841765092724854 115481364922568570) (.w4 139122625983611118 129799674597150550 117448034642362478 256357086698082666))) (.seq (.w4 115619353587420782 118579015524614382 294776376711913862 7811753142192998) (.seq (.w4 56226789386027014 150382333741959906 142784437814496594 139263719841275562) (.w4 141520493234294642 77865617248686250 129693592089462898 117305476107145898)))))) (.seq (.seq (.seq (.seq (.w4 149256665514709706 8377404707114854 141797342677632082 7819926464826414) (.seq (.w4 129833994739449862 129974689240521610 281123135143482806 130397601680526966) (.w4 149960048137670826 120018108834979982 292526522556817341 55803636082610502))) (.seq (.w4 130959340445041614 204988710923731150 141796638262363218 36108161624247030) (.seq (.w4 281123135180571778 33992357732880310 139263719991869446 293231137710607994) (.w4 119137799452168050 150948805433263047 55809979829263114 38920171289251454)))) (.seq (.seq (.w4 294776376701685694 141520123738522922 7818461958705022 211233041355782) (.seq (.w4 248054073217720430 130397739100216306 139127955943395494 272643938889437018) (.w4 91130631269191634 119982228580270302 85923533095505210 115197596447216646))) (.seq (.w4 130113880537241014 149401302960245110 204987663054082190 251709253581737170) (.seq (.w4 276201777046555946 294776376673116550 139549798901547198 292100663527804794) (.w4 278591578473565818 130255399610683318 138138090525626534 284791229494960270))))) (.seq (.seq (.seq (.w4 34273549231261234 116467755663820858 118579015496177346 141520123738525282) (.seq (.w4 211443517296510 130397532952666222 139127955943395494 119563047267045206) (.w4 49476221752772058 119137391423587830 129974822229051394 130111969167345530))) (.seq (.w4 242284433109358358 11056351861083782 6686269839705574 118861143300177926) (.seq (.w4 301956604412764270 146019604696073298 148270923390848610 149397428898562286) (.w4 138841765092593806 293230815578230646 138138090506361842 139579928287973542)))) (.seq (.seq (.w4 126738079023308485 150101107740053110 293230772628426610 39900109936105154) (.seq (.w4 140811767938745806 117448047631077278 237499298407973262 127304881523720554) (.w4 102669713701668830 55944863257005102 301953104007335898 128005073095958714))) (.seq (.seq (.w4 150241587527618834 150382587029164182 139263986137108326 139122625983619214) (.w4 118856333076402006 58621727443553587 65092799960909410 138138077642819390)) (.seq (.w4 258996379720949902 118575918950582918 95495821218713775 6546004862241246) (.w4 115374141064289894 0 0 0)))))))
def a26 : List (Nat × Nat) := [(159,84626836699537329268924421),(984,59821264096851122553664650409763143705),(991,608035430805528605),(926,792707755747409950),(844,1287474868053764595198151657312349059231413414990191982628839822172174),(981,15311716412270673363079),(1067,8397469763365011942429084600746063),(819,421701760891263774603345721614191673164512634791344885882566631503133974581737836281350750220)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x27da4fb09f593ea27d24fa09f393e627ca4f909f193e227c24f809ef93de27ba4f709ed93da27b24f60850103c1fd237185420a7314e429c45310a5c147e278049608d50ffa1fdc3f887080d98197832485b10a7814e02860505098011381f483c907120e201b1035e0554072408500e800de01a000c8018 else (if page < 2 then 0x285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a5050a09941228225040a07940e281a5030a05940a28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee else 0x28da51b0a35946a28d251a0a33946628ca5190a31946228c25180a2f945e28ba5170a2d945a28b25160a2b945628aa5150a29945228a25140a27944e289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e)) else (if page < 5 then (if page < 4 then 0x295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37946e else 0x29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af) else (if page < 6 then 0x2a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d4a7a14f329e453c4a7814ef else 0x2ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a825500a9f953e2a7a54f0a9d953a2a7054dca9b15352a6854cca991531))) else (if page < 10 then (if page < 8 then 0x2b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab99572 else (if page < 9 then 0x2be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b2 else 0x2c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f2)) else (if page < 12 then (if page < 11 then 0x2ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b199632 else 0x2d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b399672) else (if page < 13 then 0x2de65bc8b7896f02dde5bb8b7696eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b2 else 0x2e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f4)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a9734 else (if page < 16 then 0x2f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb1775 else 0x2fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b5)) else (if page < 19 then (if page < 18 then 0x306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f5 else 0x30e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835) else (if page < 20 then 0x316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b1875 else 0x31e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5))) else (if page < 24 then (if page < 22 then 0x326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c819902320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f5 else (if page < 23 then 0x32ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936 else 0x336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb9976)) else (if page < 26 then (if page < 25 then 0x33ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6 else 0x346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f6) else (if page < 27 then 0x34ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36 else 0x356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a77))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x35ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7 else (if page < 30 then 0x366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af7 else 0x36ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b3f367c6cf4d9e1b3b36746ce4d9c1b37)) else (if page < 33 then (if page < 32 then 0x37706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc09b8036fe6df8dbe9b7c36f66de8dbc9b78 else 0x37f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb9) else (if page < 34 then 0x387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf9 else 0x38f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39))) else (if page < 38 then (if page < 36 then 0x397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c79 else (if page < 37 then 0x39f273e0e7b9cf639ea73cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9 else 0x3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa)) else (if page < 40 then (if page < 39 then 0x3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a else 0x3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b) else (if page < 41 then 0x3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf3b7c76f4ede1dbb else 0x3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3cf679e8f3c9e783cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b else (if page < 44 then 0x3d767ae8f5c9eb83d6e7ad8f5a9eb43d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d467a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e843d067a08f409e803cfe79f8f3e9e7c else 0x3df67be8f7c9ef83dee7bd8f7a9ef43de67bc8f789ef03dde7bb8f769eec3dd67ba8f749ee83dce7b98f729ee43dc67b88f709ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed03d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d867b08f609ec03d7e7af8f5e9ebc)) else (if page < 47 then (if page < 46 then 0x3e767ce8f9c9f383e6e7cd8f9a9f343e667cc8f989f303e5e7cb8f969f2c3e567ca8f949f283e4e7c98f929f243e467c88f909f203e3e7c78f8e9f1c3e367c68f8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e9efc else 0x3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f403e7e7cf8f9e9f3c) else (if page < 48 then 0x3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c else 0x3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fce7f98ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc))) else (if page < 52 then (if page < 50 then 0x407680e901ca038406e80d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc else (if page < 51 then 0x40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a06840ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815902aa05440a68149028a050409e8139026a04c40968129024a048408e8119022a04440868109020a040407e80f901ea03c else 0x417c82f505e20bb417482e505c20b7416c82d5059a0b2416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d045208941108219042a08441068209040a08040fe81f903ea07c)) else (if page < 54 then (if page < 53 then 0x41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf else 0x427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff) else (if page < 55 then 0x42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f else 0x437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x43fc87f50fe21fb43f487e50fc21f743ec87d50fa21f343e487c50f821ef43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf else (if page < 58 then 0x447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff else 0x44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f)) else (if page < 61 then (if page < 60 then 0x457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b45148a251442287450c8a15142228345048a05140227f else 0x45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf) else (if page < 62 then 0x467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c5518a231346248c45188230f461c8c35186230b46148c251842307460c8c15182230346048c0518022ff else 0x46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f))) else (if page < 66 then (if page < 64 then 0x47808ef91dea3bc47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f else (if page < 65 then 0x4804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f211e323c547888f0d1e123c1 else 0x48849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c90152022403)) else (if page < 68 then (if page < 67 then 0x490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46548c8918d231246148c0917d22f245d48b8916d22d245948b0915d22b245548a89149228a450489e9139226a44c48969129224a448488c91152222443 else 0x498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486) else (if page < 69 then 0x4a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6 else 0x4a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d25194a30945d28b25144a269445288250e4a1a9431285a50a4a129421283a506)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b10961d2c325854b08960d2c125814b0095fd2bf257d4af895ed2bd25794af095dd2bb25754ae895cd2b925714ae095bd2b7256d4ad895ad2b525694ad0959d2b325654ac8958d2b125614ac0957d2af255d4ab8956d2ad25594ab0955d2ab25554aa8954d2a925514aa0953d2a7254d4a98952d2a52549 else (if page < 72 then 0x4b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b40967d2cf259d4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c52589 else 0x4c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c9)) else (if page < 75 then (if page < 74 then 0x4c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d3052609 else 0x4d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d3252649) else (if page < 76 then 0x4d909b1d36326c54d889b0d36126c14d809afd35f26bd4d789aed35d26b94d709add35b26b54d689acd35926b14d609abd35726ad4d589aad35526a94d509a9d35326a54d489a8d35126a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d3452689 else 0x4e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e94dd09b9d37326e54dc89b8d37126e14dc09b7d36f26dd4db89b6d36d26d94db09b5d36b26d54da89b4d36926d14da09b3d36726cd4d989b2d36526c9))) else (if page < 80 then (if page < 78 then 0x4e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d4e589cad39527294e509c9d39327254e489c8d39127214e409c7d38f271d4e389c6d38d27194e309c5d38b27154e289c4d38927114e209c3d387270d4e189c2d3852709 else (if page < 79 then 0x4f129e213c3a7854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a52749 else 0x4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e613cba7964f2a9e513c9a7924f229e413c7a78e4f1a9e313c5a78a)) else (if page < 82 then (if page < 81 then 0x5014a0254042807500ca01540228035004a00540027ff4ffc9ff53fe27fb4ff49fe53fc27f74fec9fd53fa27f34fe49fc53f827ef4fdc9fb53f627eb4fd49fa53f427e74fcc9f953f227e34fc49f853f027df4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca else 0x5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b5054a0a54142827504ca09541228235044a085410281f503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f501ca035406280b) else (if page < 83 then 0x5114a2254442887510ca21544228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b else 0x519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba5172a2e145ba8b6516aa2d1459a8b25162a2c1457a8ae515aa2b145428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x5222a441487a90e521aa43148529095210a41d48329055208a40d48129015200a3f947ea8fc51f6a3e947c28f751eca3d1479a8f251e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e651caa391471a8e251c2a38146fa8de51baa37146da8da51b2a36146ba8d651aaa351469a8d251a2a341467a8ce else (if page < 86 then 0x52a8a54d4a9295152a0a53d4a7294d5298a52d4a529495290a51d4a329455288a50d4a129415280a4fd49f293d5278a4ed49d29395270a4dd49b29355268a4cd49929315260a4bd497292d5258a4ad49529295250a49d49329255248a48d4912920523ea47548e291b5234a46548c2917522ca451489a912 else 0x5328a64d4c929915320a63d4c7298d5318a62d4c529895310a61d4c329855308a60d4c129815300a5fd4bf297d52f8a5ed4bd297952f0a5dd4bb297552e8a5cd4b9297152e0a5bd4b7296d52d8a5ad4b5296952d0a59d4b3296552c8a58d4b1296152c0a57d4af295d52b8a56d4ad295952b0a55d4ab2955)) else (if page < 89 then (if page < 88 then 0x53a8a74d4e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb2995 else 0x5428a84d5092a115420a83d5072a0d5418a82d5052a095410a81d5032a055408a80d5012a015400a7fd4ff29fd53f8a7ed4fd29f953f0a7dd4fb29f553e8a7cd4f929f153e0a7bd4f729ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f129e153c0a77d4ef29dd53b8a76d4ed29d953b0a75d4eb29d5) else (if page < 90 then 0x54a8a94d5292a5154a0a93d5272a4d5498a92d5252a495490a91d5232a455488a90d5212a415480a8fd51f2a3d5478a8ed51d2a395470a8dd51b2a355468a8cd5192a315460a8bd5172a2d5458a8ad5152a295450a89d5132a255448a88d5112a215440a87d50f2a1d5438a86d50d2a195430a85d50b2a15 else 0x552aaa515492a915520aa3d5472a8d5518aa2d5452a895510aa1d5432a855508aa0d5412a815500a9fd53f2a7d54f8a9ed53d2a7954f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154c0a97d52f2a5d54b8a96d52d2a5954b0a95d52b2a55))) else (if page < 94 then (if page < 92 then 0x55aeab5956aaad455a6ab49568aad0559eab355662acb5594ab255642ac7558cab155622ac35584ab055602abf557caaf555e2abb5574aae555c2ab7556caad555a2ab35564aac55582aae555aaab1555aaaa5552aaa1553aaa6554aaa91551aaa25542aa8154faa9e553aaa7154daa9a5532aa6154baa96 else (if page < 93 then 0x5634ac6558c2b17562cac5558a2b135624ac455882b0f561cac355862b0b5614ac255842b07560cac155822b035604ac0557faafe55faabf157daaf955f0abdd57b2af555e8abcd5792af155e0abbd5772aed55d8aba9574aae855ceab99572aae455c6ab89570aae055beab7956eaadc55b6ab6956caad8 else 0x56b8ad6d5ad2b5956b0ad5d5ab2b5556a8ad4d5a92b5156a0ad3d5a62b4b5694ad255a42b47568cad155a22b435684ad055a02b3f567cacf559e2b3b5674ace559c2b37566cacd559a2b335664acc55982b2f565cacb55962b2b5654aca55942b27564cac955922b235644ac855902b1f563cac7558e2b1b)) else (if page < 96 then (if page < 95 then 0x5738ae6d5cd2b995730ae5d5cb2b955728ae4d5c92b915720ae3d5c72b8d5718ae2d5c52b895710ae1d5c32b855708ae0d5c12b815700adfd5bf2b7d56f8aded5bd2b7956f0addd5bb2b7556e8adcd5b92b7156e0adbd5b72b6d56d8adad5b52b6956d0ad9d5b32b6556c8ad8d5b12b6156c0ad7d5af2b5d else 0x57b8af6d5ed2bd957b0af5d5eb2bd557a8af4d5e92bd157a0af3d5e72bcd5798af2d5e52bc95790af1d5e32bc55788af0d5e12bc15780aefd5df2bbd5778aeed5dd2bb95770aedd5db2bb55768aecd5d92bb15760aebd5d72bad5758aead5d52ba95750ae9d5d32ba55748ae8d5d12ba15740ae7d5cf2b9d) else (if page < 97 then 0x583ab07160dac1a5832b06160bac16582ab051609ac125822b041607ac0e581ab031605ac0a5812b021603ac06580ab011601ac025802b0015ffabfe57faaff15fdabfa57f2afe15fbabf657eaafd15f9abf257e2afbd5f72bed57d8afad5f52be957d0af9d5f32be557c8af8d5f12be157c0af7d5ef2bdd else 0x58bab17162dac5a58b2b16162bac5658aab151629ac5258a2b141627ac4e589ab131625ac4a5892b121623ac46588ab111621ac425882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a5852b0a1613ac26584ab091611ac225842b08160fac1e)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x593cb27564e2c9b5934b26564c2c97592cb25564a2c935924b2456482c8f591cb2356462c8b5914b2256442c87590cb2156422c835904b2056402c7f58fcb1f563e2c7b58f4b1e563c2c7758ecb1d563a2c7358e4b1c1637ac6e58dab1b1635ac6a58d2b1a1633ac6658cab191631ac6258c2b18162fac5e else (if page < 100 then 0x59bcb37566e2cdb59b4b36566c2cd759acb35566a2cd359a4b3456682ccf599cb3356662ccb5994b3256642cc7598cb3156622cc35984b3056602cbf597cb2f565e2cbb5974b2e565c2cb7596cb2d565a2cb35964b2c56582caf595cb2b56562cab5954b2a56542ca7594cb2956522ca35944b2856502c9f else 0x5a3cb47568e2d1b5a34b46568c2d175a2cb45568a2d135a24b4456882d0f5a1cb4356862d0b5a14b4256842d075a0cb4156822d035a04b4056802cff59fcb3f567e2cfb59f4b3e567c2cf759ecb3d567a2cf359e4b3c56782cef59dcb3b56762ceb59d4b3a56742ce759ccb3956722ce359c4b3856702cdf)) else (if page < 103 then (if page < 102 then 0x5ac0b5796aead5c5ab6b5696acad585aaeb5596aaad545aa6b5496a8ad505a9eb5396a6ad4c5a94b5256a42d475a8cb5156a22d435a84b5056a02d3f5a7cb4f569e2d3b5a74b4e569c2d375a6cb4d569a2d335a64b4c56982d2f5a5cb4b56962d2b5a54b4a56942d275a4cb4956922d235a44b4856902d1f else 0x5b40b67d6cf2d9d5b38b66d6cd2d995b30b65d6cb2d955b28b64d6c92d915b20b63d6c72d8d5b18b62d6c52d895b10b61d6c32d855b08b60d6c12d815b00b5fd6bf2d7d5af8b5ed6bd2d795af0b5dd6bb2d755ae8b5cd6b92d715ae0b5bd6b72d6d5ad8b5ad6b52d695ad0b59d6b32d655ac8b58d6b12d61) else (if page < 104 then 0x5bc2b7816efadde5bbab7716edadda5bb2b7616ebadd65baab7516e9add25ba2b7416e7adce5b9ab7316e5adca5b92b7216e3adc65b8ab7116e1adc25b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb65b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d52da95b50b69d6d32da55b48b68d6d12da1 else 0x5c42b88170fae1e5c3ab87170dae1a5c32b86170bae165c2ab851709ae125c22b841707ae0e5c1ab831705ae0a5c12b821703ae065c0ab811701ae025c02b8016ffadfe5bfab7f16fdadfa5bf2b7e16fbadf65beab7d16f9adf25be2b7c16f7adee5bdab7b16f5adea5bd2b7a16f3ade65bcab7916f1ade2))) else (if page < 108 then (if page < 106 then 0x5cc2b98172fae5e5cbab97172dae5a5cb2b96172bae565caab951729ae525ca2b941727ae4e5c9ab931725ae4a5c92b921723ae465c8ab911721ae425c82b90171fae3e5c7ab8f171dae3a5c72b8e171bae365c6ab8d1719ae325c62b8c1717ae2e5c5ab8b1715ae2a5c52b8a1713ae265c4ab891711ae22 else (if page < 107 then 0x5d44ba857502e9f5d3cba7574e2e9b5d34ba6574c2e975d2cba5574a2e935d24ba457482e8f5d1cba357462e8b5d14ba257442e875d0cba157422e835d04ba057402e7f5cfcb9f573e2e7b5cf4b9e573c2e775cecb9d573a2e735ce4b9c1737ae6e5cdab9b1735ae6a5cd2b9a1733ae665ccab991731ae62 else 0x5dd4bba57742ee75dccbb957722ee35dc4bb8176faede5dbabb6976caed85daebb5976aaed45da6bb49768aed05d9ebb39766aecc5d96bb29764aec85d8ebb11761aec25d82bb0175faebd5d78baed75d2eb95d70badd75b2eb55d68bacd7592eb15d60babd7572eac5d56baa9754aea85d4eba99752aea3)) else (if page < 110 then (if page < 109 then 0x5e5abcb1795af2a5e52bc997922f235e44bc857902f1f5e3cbc7578e2f1b5e34bc6578c2f175e2cbc5578a2f135e24bc457882f0f5e1cbc357862f0b5e14bc257842f075e0cbc157822f035e04bc057802eff5dfcbbf577e2efb5df4bbe577c2ef75decbbd577a2ef35de4bbc57782eef5ddcbbb57762eeb else 0x5f0cbe157c22f835f04be017bf2f7c5ef2bde17bbaf765eeabdcd7b7af6e5ed6bda97b4af685eccbd8d7b12f605ebebd757ae2f585eaebd597aaaf535ea4bd457a82f4e5e9abd317a5af4a5e92bd217a3af465e8abd117a1af425e80bcfd79f2f3d5e76bce979caf385e6ebcd979aaf345e66bcc57982f2e) else (if page < 111 then 0x6d76c8a9a5e373a638acb39b2f335d6ca6d545ac2b76b607cdb6994eb16c6f22de6189b317f608ac9b1bd130856eaad11da7434ed614ee195c2db8366af4c325a3fb5f36fa6c34996c38745f5abea17d3afa55f48be8d7d02f9f5f3cbe717cdaf975f2cbe557c9af925f22be417c6af8c5f14be257c42f87 else 0x3346687ccfa19afb3b167e4cfad85930e267c0cd0da04b24267b6d70dbbdb60f6d1ac14db773462)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12307 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12307)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 21, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7125) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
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
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
        · by_cases he56_59 : i<3776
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
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
        · by_cases he63_66 : i<4224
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
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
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
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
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
          · by_cases he80_82 : i<5248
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
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
        · by_cases he84_87 : i<5568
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
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := outPg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
            · have h := outPg98 ⟨i-6272,by omega⟩
              rw [show 6272+(i-6272)=i by omega] at h
              exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
        · by_cases he105_108 : i<6912
          · by_cases he105_106 : i<6784
            · have h := outPg105 ⟨i-6720,by omega⟩
              rw [show 6720+(i-6720)=i by omega] at h
              exact h
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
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
