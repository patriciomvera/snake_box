import Lean
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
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
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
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

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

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
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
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

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

namespace C6Projection
def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 16 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 16 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7Literal
def rootWords : List Nat := [0x3805,0x40803004,0x940a805,0x1140a805,0x8204404805006005,0x5c07807,0x9c0b807,0x11c0b807,0x11c13807,0xb406805,0xb40e80d,0x1340e80d,0x1341680d,0x8604c05807006804,0xbc07807,0x13c07807,0xbc0f80f,0x13c0f80f,0x13c1780f,0x780d,0x1080f,0x1080d,0x28821,0x1100a00800700c,0x1540e815,0x1540a805,0x1541a815,0x2541a815,0x2542a815,0xaa0d40a805,0x4504a0540680700a804,0x1642a815,0x8a903,0x7c0b807,0xdc0f817,0x15c0f817,0x25c0f817,0xdc0b807,0x15c0b807,0x15c1b817,0x25c1b817,0x25c2b817,0x1642b817,0x2644b817,0x8c0980b00e010014,0x8c0980b00e010016,0x8c0980b00800b014,0x8c0980700800b014,0x8c0580700800b014,0x8c911,0xf81d,0x1d81d,0x2d81d,0x1d81f,0x2d83b,0x11a0b40e80f01c,0x4e81d,0x8d903,0xf40e815,0x2382702e03c0400740a00c,0x23c2782f03e04007c0b00e,0x1081f,0x1041081f,0x1841081f,0x1081d,0x1041081d,0x1841081d,0x20821,0x30821,0x18420821,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0xca0a412805,0x14a0d416825,0x490520640680b012804,0x92903,0x9290d,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0xce0a413807,0x14e0dc17827,0x4985306606c0b813806,0x93903,0x940a80d00e014824,0x940a80d00e014826,0x940a80d00a413024,0x940a80700a413024,0x940680700a413024,0x94905,0x94911,0x94919,0xd60bc1682b,0x4b05606c0780b41200c,0x4b05606c0780b41500c,0x4b05603c05a0a81200c,0x96911,0x96929,0x7e0bc15827,0xde0bc15827,0xde0bc1580f,0x4b85706e07c0bc1300e,0x4b85706e07c0bc15026,0xfe1bc1f82f,0x97929,0xe60dc1a833,0x990b20e40e81b033,0x9991b,0x2682d03a03c0700d412014,0x2682d03a03c0700d419014,0x9a929,0x9a92d,0x26c2d83b03e0700dc13016,0x820fc1c837,0xfe1dc1f837,0x9b919,0x820e41b835,0x820e41b829,0x1041c837,0xe41b829,0x820e41a829,0x1041c835,0xe41a829,0x1041c829,0x1721041c829,0x1e420839,0x2e420839,0x1ec1e83b,0x820f41d82d,0xfa1041e83b,0x820f41a82d,0xfa1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x1021f42083d,0xfe1041f83b,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0x17e1041f82f,0xfe1041f81f,0x17e1fc2083f,0xfe0fc1d82f,0xfe0fc1b82f,0x1021fc2083f,0x820fc1e839,0x1821041f83d,0x1821041f839,0x1821041e839,0x1822042083d,0x1021041c821,0x18220420821,0x500600800820f01c020,0x500600800820f81c020,0x500600800820f81e020,0x500600800820f81e038,0x5006004107c0f01c020,0x5004004107c0f01c020,0xa0911,0xa0919,0xa0929,0xa092f,0xa0935,0xa0937,0xaa13424845,0xca13424845,0x9a12422805,0xca15424845,0xaa12422805,0xaa13422805,0xba15426845,0xae13c24847,0x9e12423807,0xce15c24847,0xae12423807,0x520640680b014024844,0x520640680b014024846,0x520640680b012423044,0x520640680a012423044,0x520640580a012423044,0x290320340580a012423044,0x520340580a012423044,0xa4911,0xa4919,0xa4929,0xa492d,0xa492f,0xa4937,0xa4941,0xb613c2684b,0xd613c2684b,0xba13425845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0xa692f,0xa6941,0xa6949,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c1b82f05009e1282300e,0xa7919,0xa7949,0xa794d,0x1442784d,0x14427849,0x1c42884f,0x14426849,0x1842884d,0x1c42884d,0x18428849,0x1c428849,0x1c430851,0x1520e41682a053,0xea15422815,0x2a83503a05c0b015422014,0x2a83503a05c0b015429044,0xaa941,0x1ae1dc2c857,0xee15c29847,0xee15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0xfe1dc2f857,0xab919,0xab937,0xb215c2a849,0x1642b855,0xc21642b849,0x1842c857,0x1642b849,0x1842c855,0x1642a849,0x1e42c855,0x3642c855,0x1842c849,0x1e430859,0x1e42c849,0x1ec2e85b,0x1ec2d84b,0xba16c2a84d,0xfa1742d855,0xc21742a84d,0xfa1842e855,0x1ba1842e855,0xfa1842e84d,0x1ba1842e84d,0x1ba1f43085d,0xfa1742a84d,0xba1542681d,0x1ba1742a84d,0xfa1742a81d,0x1ba1f42e855,0xfa1742681d,0x1ba1f42e84d,0x2b83703005d0b41502601c,0xae91b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1fc3085f,0xfe17c2b84f,0xfe17c2b81f,0x1be1fc2f857,0x1be1fc2f84f,0x1842f85d,0x1842e821,0x2c02003085e0b816028020,0xb0919,0xb0929,0xb0941,0xb0949,0xb0955,0x33865,0x35865,0x39865,0x35867,0x39867,0x3986b,0x1620e41a833064,0xb1903,0xb191b,0xb1953,0x5983b06e0d019c23026,0xe21a433849,0xd219c24829,0xe21a432849,0xd219424829,0xf21c434849,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21a424829,0x1bc3686b,0x1ec3584b,0x1ec3582b,0xfa1c43686b,0xfa1b43582d,0xda1ac2682d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x1021f43886d,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43782f,0xfe1bc2782f,0x1de1fc3782f,0x1021fc3886f,0x1e23bc3886f,0x1e22043886f,0x1e22043886d,0x5c0780800e21b034050,0x5c0780800e21b834050,0x5c0780800e21b836050,0x5c0780710dc1b034050,0x5c0780800e21b836068,0x2e03c0400710dc1b034050,0x5c0400710dc1b034050,0xb8911,0xb8919,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb8967,0x1ec3a873,0xfa1d439855,0xfa1d439835,0xfa1e43a855,0xfa1e43a835,0x1ea1e43a835,0xfa1d432855,0xfa1d432835,0xfa1d42a835,0x1ea1f43a855,0x1ea1f43a835,0x2e83d03c0750e41902a034,0xba903,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc2b837,0x1ee1e43b837,0xfe1dc39837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0x1e43a869,0x1e434839,0x2f02003c8760e81a02c038,0xbc919,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0xfa1ec3a83d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe919,0xbe941,0xbe949,0xbe971,0xfe1ec3b83f,0xfe1ec2f83f,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf911,0xbf919,0xbf941,0xbf949,0xbf961,0xbf971,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x1021e430841,0x1021c430841,0x3004004087e0f81e038060,0xc0903,0x16a2744c895,0x1aa2744c895,0x1aa2d44c895,0x1aa2644a815,0x1aa2d44a815,0xd41382604a814,0xb41382604a814,0x1ea3545a895,0x16e27c4c897,0x1ae2dc4c897,0x16e27c4b817,0x1ae27c4b817,0x1ae2dc4b817,0xd613c2604b816,0xb613c2604b816,0x1b235c4c897,0x2644b895,0x2e44c897,0x2e44c895,0x3645c899,0x4f89d,0x5d89d,0x6d89d,0x5d89f,0x6d89f,0x6d8bb,0x1b42e84f09c,0x2f44e895,0x3744e895,0x3745e89d,0x37c4f897,0x16a2b4548a5,0x16a2a452825,0x16a2b452825,0x1682b052824,0x1582a052824,0x16e2bc548a7,0x16e2bc53827,0x16c2b853826,0x15c2a053826,0x1d22a453829,0x740b815229852028,0x3b45682d,0x578ad,0x578a9,0x608af,0x788af,0x568a9,0x608ad,0x788ad,0x608a9,0x788a9,0x788c1,0x1762dc5a8b3,0x1762dc59833,0x1722dc5a8b3,0x17a2d459895,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1722dc4b837,0x17e2dc4b837,0x16e29c4b837,0x3d85f0b816e2984b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x2e45b8b5,0x1822e45b899,0x3045c8b7,0x2e45b8a9,0x2e45b899,0x2e45b839,0x3045c8b5,0x2e45a8a9,0x2e45a899,0x3045c8a9,0x3045c899,0x3045c839,0x2e454899,0x2e44c839,0x2f45d8b3,0x3ec5e8bb,0x1822f45d8b5,0x1fa3045e8bb,0x17a2ec5a8ad,0x1fa2f45d8b5,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x3f05e8ba1682b04e03c,0x1822fc5d8b7,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1fe2fc5b8af,0x1fe2fc5b83f,0x3045c841,0x40460841,0x800c117c2f05c040,0x1d236464849,0x3a064848,0x36064848,0x1d036064848,0x3a06c0c9,0x1d83706684c,0x3b06684c,0x3706684c,0x1d83706684c,0x3b06e0cd,0x1dc3786784e,0x3b86784e,0x3786784e,0x1dc3786784e,0x3b86f0cf,0x1fe3bc6f8cf,0x1ea3746a895,0xf41b03544a054,0xdc1b03544a054,0xf41b83606a854,0x3746c8d5,0x1fa3d46e8d5,0x1ee37c6b897,0xf61bc35c4b056,0xf61b035c4b056,0xde1b035c4b056,0xf61bc3606b856,0xf61bc3606b896,0x37c6c8d7,0x3dc6c8d7,0x1fe3dc6f8d7,0x3646b8d5,0x3646b8d5,0x6c8d7,0x3646b899,0x3646b899,0x3646a8c9,0x6c8d5,0x3646a899,0x3646a8c9,0x1b235464899,0x3646a899,0x3646a859,0x6c8c9,0x36464899,0x6c899,0x6c859,0x36464899,0x3644c859,0x37c6e8db,0x3746d8d5,0x3746d8cd,0x3f46e8db,0x3746a8cd,0x3f46e8d5,0x3746a89d,0x3746a85d,0x3f46e8cd,0x3746689d,0x3f46e89d,0x3f46e85d,0x1ba3546685d,0x1fa3746a85d,0x1fa3746685d,0x37c6d8d7,0x37c6d8cf,0x3fc6f8db,0x37c6b8cf,0x3fc6f8d7,0x37c6b89f,0x37c6b85f,0x3fc6f8cf,0x37c6789f,0x37c6785f,0x3fc6f89f,0x3fc6f85f,0x1fe37c6b85f,0x37c6e8d9,0x4046f8dd,0x37c6e861,0x4046e861,0x2003706c060,0x2003786c060,0x2003786e060,0x1bc3706c060,0x1001bc3706c060,0x2003786e0d8,0x3c4748c9,0x3c4748a9,0x3c474869,0x3a4648a9,0x3a464869,0x3a454869,0xf01d232054068,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0xfc1e03b45606c,0x1fe3c4778cf,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0xfe1de3385706e,0xfe1e03bc5706e,0x3c4778ed,0x3c4778e9,0x3c477871,0x3c4768e9,0x3c474871,0x800f11dc3b074070,0x3f47a8d5,0x3f47a8b5,0x3f47a875,0x3d46a8b5,0x3d46a875,0x3fc7b8d7,0x3fc7b8b7,0x3fc7b877,0x3dc6b8b7,0x3dc6b877,0x3dc5b877,0x1fe3dc6b8b7,0x4047b8f5,0x3dc7a8e9,0x3dc7a8b9,0x3dc7a879,0x4047b8e9,0x3dc748b9,0x4047a8e9,0x4047a879,0x3d4748b9,0x800f41d03605c078,0x800f61d03605c078,0x7b0f41d03605c078,0x800f61e83605c078,0x800f61e83a05c078,0x800f61e83a06c078,0x800f61e83a06c0b8,0x1fa3ec5d87b,0xfc1f63685d07a,0x1fa3d4768bd,0x1fa3d46e8bd,0x1fa3d46e87d,0x4007e8f41d83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x4007f8f61dc3785f07e,0x4007f8fa1ec3785f07e,0x4047f8fd,0x2023fc7e8c1,0x4047f8f1,0x808ff,0x4047f8c1,0x4047f8f1,0x4047f8c1,0x4047e8f1,0x808fd,0x4047e8c1,0x4047e8f1,0x4047e8c1,0x808f1,0x40478881,0x808c1,0x80881,0x40460881,0x404788c1,0xd712e1e42b817,0xff1522643f829,0x16e26430837,0xc918226424841,0xd71822642b841,0x18226430841,0x1822643c841,0xcd19226426849,0x19226430849,0x1922643c849,0x1ae26430857,0x1ae2643c857,0x1e226438861,0x2643c861,0x6b8c116e15c20837,0xd716e1e42b837,0x16e1e430837,0x668c918213424841,0xc918218424841,0x788c91821c424841,0x7b8c91821dc24841,0xef1821bc30841,0x1921e430849,0xf11921e438849,0x1ae1e430857,0xfb1ae1ec3c857,0x54028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0x6a054,0x6b056,0x78070,0x7e07c,0x7f07e,0x1a83302a04c,0x1e03303804c,0x1f83303e04c,0x1ac3382b04e,0x1f83503e054,0x102004,0x295205,0x103006,0x29f52b,0x29f207,0x150295a07,0x2aa53f,0x2ab541,0x2b4555,0x2b5557,0x2bf569,0x2c056b,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x2e95bd,0x2ea5bf,0x2eb5c1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3075fb,0x3085fd,0x3095ff,0x31160f,0x312611,0x313613,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x132064,0x38b703,0x1c6381a65,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
def store : Replay.Store := C6Projection.mkStore 10 rootWords
def prog : ReplayFast.Prog := (.seq (.seq (.seq (ReplayFast.packedGroup 6 0x8d239dc45d0bcd1ce622985e48e6f070439a81c5038217b427985e28e6b112c2f147338112016c37a873180a211d2397c3d70bd91cb62f484850e261ca4395c52d096211aa394c5ef06ba1c9e1b087178e0e17b2357c5ef0bc214cc29a85dd022a053419283188dcb12c425785ef04f21792390c03d0082000a389c70f0e26174439085ed04c6070c2f484830e0a1b942ca85e90906139c2ca870f0e26174439085ed04c6070c2f484830e0a12c425785ef0bca09e435886af0be11b962f080870d7a12c425785ef0bca0d7c13c82a30586053c09486e48d7b178404385d10bda17a423586b508d214b429a85dd0e3217bc08a835f029a05740b082c3016e02e435d80e90d7a0a8c13682a48d7b025c05680ab0006038435c46b18ba217b41a486ef05860ae405c80a30dcb1b7c2ed47218e0e17a424187210e0e17a424186ad0bde1b9438985d10e1e09a435885f10e0a021c09583d70796053c2ed815d0d651c862c884e90996179c26886b10be21ab42f7870f0e261744382808702560d2c390826b0d7a0cf438d832f0a7e0bf423a8559072211d41f4870c8d7b17c41a586e28e431c1438985e909061ac42f8859109d2132c2f383cb025617442ed80a3052e009436680b88e3b1c641bd471b852e1c7e1e585da8dc70f5c0a7470787ae178238cc377006e1772387c5e90bc6120c22447138bd2120c39286ff0e2617a4241853f0e1e177438c87130bd2120c383853f099a1c2423d81d10dc51c662f882fd0e32045404385e909061c1c29f870501e60bf41a5847508f2014426585e70e3e14fc20683fb0e191c7e38f84fd09ea17b437882c30d4d1c7e2ac84e10e3e0e3c234471f810e17a42ca84e102a611a40ad803700bd1c6623a85ef0a5a1c62392c4490bc51c4e38785dd0bd2120c38287130dfe021c39281e90e1217c4095871f0bd2120c38485f10256021c2ee84b3096217bc08a834b0e36132c26885e70e3a0c94390471d8e46119c01b837b07261c7414686f1067a0cba38ec4e10e391c6e2f484af0bca12c404385dd090611dc23c871b0e311c7e23584690a5a00dc2f7811506961c7c23a8051071e017c0ad87208e4b1c4c38785dd0bd2120c38286e30e4a1c4c37180870e1e17742f484830e0a12cc25884af0bde179408a81bb0d7a12c42f78115095e179404384830e3611d423d804f099a17c4095834b0e2e0c9419181530b4a016a35ec467006e0dec1c986bd00c2056c39385370be204ac1a581530de2165438e472788f613842ae472588d61c7c23a804f0dae139a391c4af0bca12c438b472187a6054a38fc54509cd1c762f684f50aad1c6e2f781150a6e17c4095834b0e2e0c940ab46e3810e1c3c2ee85e909061c1402887190a5a1b5c37185ef0a6e11c408a85f109de04ac1a584af0bca1c5c19281530de217b42cd84e88dc7014438785dd0bd2120c38286d709ce14b42f78483095e17940dd86e30722156427e84f50e291b8e2f7808700b60c8c38b834b06be1b8a38cc5e908ce11ac25985dd006e0e3c1bd46d78bd214b42f78115010e16542c885970bda05340ad832500c200dc23484af0dae179238bc5ef0dae1c461ea85ec8e2b17b41af84af0bca09e436b832905451c4e38785dd0bd2120c38287130e1e1c142f484830e2a177401b81f7090612cc25884af06f617bc2f285b3071e0b6c372870908ee17c426587110bcd1c56235855309cd1c4e2348467096212bc2f285530dfe13a40fb85ef06b60b7426584cd0bce17c4388c3d5037617b412f8279051a0c2418682ac8e0f0bbc17982f50e0e17c2387c70f0bd2120c35a84af0bca12c425487050a66119c1bb837307a607dc2f785e1010e0d6c02c815b05661c440dd85910afe17b42f8825f04f21bba388c711025604b42f88537099a11e423d85770b3a16ec1c585cf073a159a388c14f0bc11c3e2f484830d6a12bc2f281bb096217bc38285330806119c1bb837307a6178404386bd00be056c38785970afe1b0c2f8470f8bc2157429b85f102560d2c0a7470d88f211d4267870b80a20e2a384c5370e0f133423c46bd809e014423a86bd08ea120423b46bd88ee14fc2f884e109961344095834b0aae179c27a84fd0bda09e414686bd05451c1607d80fd0dfe1742381c3d30ba11c0610582090e02130410284c3041217ca380c4bf0bed1bfe1e985e08dfb090412182450d0e1a3c34c868b0d261a6c34b46fb8252028c0a9815d01791be60dd816502f51bde1f2837d07cd1bd604481e7009e016a379c28f06920a9a378c35502ad1bbe151829b05511bb6037807300051bae187831106260c54374c24d04a201ba373c6970d361a62372c359068e1b8e2f686b10be11b8608b83cd0ba91b7e1e483c50bc2175404386dd822e053236dc263016d1b66162817a8daf045413c82190ada0b9c18c46d5850a045c18c46d3880214cc2ae46d1891614dc2ac46cf811a02f2366c0df01b11b2e30c86230c56187a364c433086e0e8a363c4d308b11b1614782a48d8704ac0a746c18262053a35fc2a50d7b0d0c19746bb812a02da35cc24f04991ade04680c88d6b11a41be846a8d67028c05c46b18b061abe26684e88d5b163425884e68d57134c2c184e88d53093412780028d4f0a340dc82a48d4b126c27346a389ea13dc05c46a1861e0c44126469f84f209f434ec4510bc9) (ReplayFast.packedGroup 6 0x1da43bd87788f0b17a424785d10bda1d7c04487130bd6013c0f3870500b60acc2f487630efa0a8c3c086e50bde1bfe13c87388ee71dcc2f484970e521d7a3b9c75f0ee61db42ee87050e2617ac0f3804f0dfe17a424b87810bde02242d38115029a056c19280610e32119c39184688ee717443b985e9092e1c143af80890e2617ac02785a10eea178c3c283cb0ebe17a424b87750bc617443b987630e0a02242f6826309fe1e1c2d386bd0e02139425886e50d5e155a3c3c3c90bc11e162ed80a30f0a098c13585ed0b22156418187770b4e04a4387816301dd1e162f185d10bd21d7c3b187050e2617ac0f380890172031411c818d05721e140be871902e6119c234852d0e02138c2f782350eae08842f847858112013c07e80608e531e04394478389f211323c0c72b0bd11dfe10f817303ad1df613182670e691dee279844c8ef3178c0b9817c8eef1d642f047758b5a11223b9c5b70ebd1db62f4875f0ec61c1438985eb03ce0224027876700b6056c11b876d0bc21dcc3b685e10ebe022438985eb009e079c382876700b608dc0ad85e90ec61dd424785e88eeb1ad438084b10bde0d8438782350bb6087c3b447738bda0da40a7870f0256176c2f88773043e08d424787010d691dce2f385190d8d1dc62f3851308b51dbe3b485da8edb0f4c3ac85d10ebe022438985eb009e079c382876700b61dae06280b901461c323b4c5e70a2a1bd23b3c5e90a66125c1b984668eb30f5c2f683d30ba21d641338765888e178a3b1c1c10e6e124c2f147618bce1cec231845a8eaf179c22f851b0a2617b434f835d054d1d6e38c837300b91d7e38285e9091e1d543af875b0bc2021c2f48757096217bc25a848f0e2617ac3aa81e9009e0f541e385ed0bb61b941af8129029e1abc0ad84670e3201823afc5d10ebe1d843ad85e1010e1d542f48757095e17940dd84b10bde12a438985eb03d2013c3b186910d2a1a5c347869b04961a623b1c5d10ebe098c12c825d0bda1a1c34083d107961a342ea85db0d0a006408b8129014619fc0aa815902b605740178763004a00ba3b1c061017a008400e85e70e32001404684d50c4618042fe87210bfe01a430386790c1619f430786750c2619c430b866d0c3a19a431586650c62198431b865d0c7a19543a486428ec3098c27486df8b2217b23afc75b0bc21d542f48757095e17940dd84b10bde1c4c2f581e9009e1d7c09485db079617b4372835f05460b0c36f475f8bc2021c2f484b10bde123c3af85d10bc2021c2f484b10bde04540aa815b02ba018405b8719011a119c2ea83d10e291d7e2ee853308ce1c64030815b0ebb0554092814e8eb717a4247859509d21d5c3aa875b0eb21d523adc3d3095e17940dd85d1096217bc1eb83c90bda176c37280a301720ae437982a90be20a4c26985e68eb30f4c1eb85d104c617b23abc5e9091e1c4c2f5875503d2013c27386d78bd2123c35a85dd08d6165436b85e08eab17a42f1848d08911d4e2f184f90926112a3a7c4550bc91d362f2850908a11d2632786488deb116c2f3473187aa1742387c5e10252053a396c3d10ba91c4e38980890e0a17a4242872d0e1e1cc429b85f10dea1c3c2f087310a6e17c409587130e5a022438287490476053a3a4c5e90e321c3c2f087310a6e17c40958713090a1cb404487050e921c04271874d0e9e079c23b805100be056c0a747498bd21c6438785e10e6214dc2f8812b0e26121439b872d01121c1423586b50a5a151c2ee85ef022a054c0ad873503e601643a682270e811bd623484670e02151c3a8873503e61d3a398c70f0bc21c4c2f484850e6e1cb404487050e621c3c38985e9090a1cb40448705046e1bd43a884668e631cc4044870109c611e40f3874904691cc623586b508d214b42ee86f50bde1cfe08a815b02991bd604487190dea0e3c39f46f58dea1cc402f475184761784299852d0bba17bc358c11502991c361e485da8e67023405b474f8e6e022439ec2350e8f0894113873a8e1f1c3c2f487130e8e1c0439e84850e5a1c143a784650e321ccc2f484850a6e16042ae85610bd2100420485550e3a119a399c5f109c61cdc044874d00b208dc11a82250e751d3e38287130bd2121438784670e5a1cf43a387010e9e1cdc04483f9081215243998237046a138c3a4870c8e9f165429685ef0a66177424287370e9e14b42f784850e6e14dc2f883d307ae0f3c39285d10bda1754131827b0d611d3e2ac83d307ae0f3c1e487250ba217b42ea85db04d609ec04680a305460ae405d474d871e16c423b474b87a60f3c2e885d5011a1b6a3a4c21f0e751c761d3871c8e1f1c4c0f9870e8e8f1c4c2f484850e6e1cb4382846b08d214b438c85ef0e8e14b42f784850e6e02241c7873f0a6e151c2f885b108ee089c39a81f30e8217bc16783d307ae0f3c2e885ed0baa098c13d82a28e8f1d1c1cb83a50e921d0c3a585370a7a17c43858227044211da3a5c47908f6088438585f107d60fe42dc858108851d263a281f30e491d1e2f486b50e3a11a23a2c08900b208dc3a04743844e13742f84741846a081c39c473f8b6211d239ec7130e7a08dc0fa85e9090a1c1439f854b0b6e1cca39fc1f50bd2121404484670e3216dc02c473d83ea17a42428737011216dc2e685bd0e7a1734384473d8e1a17c42a5846b0e02138c39d834f044a)) (.seq (ReplayFast.packedGroup 6 0xacc38a853308ce1c6439385e90eaa1c5429984670e3217b425785e5037e1b9415182c505660ca404384b10bde12d43d58755010e17b42f484b10dca12d43b985df03d207dc2f5853d08f213843a085ed0bd212bc2f281bf09621dcc2ef83f90da61e3c2ee47418e820ffc1fa86af0e391d062f684af0bca06fc258878f0aba14cc2ee47ab8eb601640828109020217443c1817b02fa05a40b3800f00060bac370831906360b4c17447278ea61744082805900be01543d685ea8d6317842ca86c907f2110c3ac872507a60f3c1e487970ba2175419482c705760b3409180190196032418c831b033e09c404680910a6a0b4c0fd85dd08ce0f7c358874b07e20fcc2a085390a7a0e0c1d585f10bd613a40f382210e4d1ac620a841f07451b5e2f48739037e1ad42ee846b0ee6177c3c085350bde1b5c35885ef0bda06fc043811502021eac1618329029a0c642ca820709cd1eae15182a70efa1c4c2e883fb09fa1eaa358c5e10b2a1ac43ac87250f2e139c0f987408e97176c2e880a907791eb629e838708e91c562f685e9095e17940df84b10bde1d542ee87150e391e5e2f682a304f61d423aac5ed0eaa1e5c39285e10b321d9c2ee85e90f0217bc1ae828b0d621eb425783d3079e17942e885d5011a006408180c901a21d2a3d6c5e90922139a3cbc7250f021d542f087590ee6177c3d0879703ca17bc3aa85e10ece17741fe85ed0f0a17a435887ad0eaa17843b385dd0ee6177c1fe85ef0b2a1ac42f485ed0dae1e5c3d08785096a12bc27182a30bca07942f787730bbe17a419482c7059e0b341688319063614d416d82d705c215742a085390a7a17c4110870f062a0c4418982350e4e01fc042879d0dd6003400782548f3b00b4015819f033a07ec0b486ec8f5b11ac29a87ac8dff14e42ae47978eaa17843cb87590bd212bc2f287550bc21d9c2ee85ef0d6217b436b878505460aec1e983cf0ba2175400c86b68f2f1d542f0859509cd1d563aa85ed0f361e5c2f4846b0a5a17bc3b385dd022a14d43b985df0f420ff43c286ff03ca1eb237fc5ed0f361e5c2f4846b0a5a17bc37f87670bba14d43c2879d09ce1654353825b04ae1e9c2f7811505860ca43d187a5063d1a9e2f687850ee6177c3d0879b0f2e17a4235852d0a6a1d9c2ee85ef022a11a41b8879d09ce16542a8857f0dfe0dd435382c306520b2415f82c506320c7c0fc8315061e1e8c014807d0e0a177408a85ed042e01bc07287af0f0a0a340b98229035a066c22681808f5f179c27684c709aa0e8c3d785df07b6038a3d7c0e901fe17441e3845b0522147a382c08300de087410d46a78bda0a942f686a70e091eb62f685ef0dfe1d0415182a704ca1c4c3d5c7a90f0e17c23d4c57f0a7215623d3c787054d1e9603e80830dd51e8e0a8814d026203fc3c485da8f4317ac29e879f870211d23cec5f10afe139a3cdc35f0f0217ba3cac131078e176a3ccc5eb0a7a1e323cbc5ed0ece17743c285e90f0217bc08a87970b2a15fc2f887990586021c080814c8f3317b437284e10e1e0a9a3cbc5e90bda1b9439287810ece17743b985df07fa1e143cb85390a7a17c42f5808702021e6408080870bde04542f485ed0dca1c943c2872b0efa0b0c3ca85a302991e662e887830f2a1d641e385db06aa04c4147814f05860a9a3cbc5ed0f1e099438985588f2b07a408080870bde04542f484af0bca17b437284b50e2a0a8c23382c306520ad416287190de205f43c8813502ee17bc18c831b05c21baa3c9c22d09d11e4600b8071010601da3c7c5ef022a17b437284b50e2a0a8c2ae832905b60c623c6c4790bd51e2e28b82990bb51d7e0f2870109c61d7c11a46d78dca1bfa3bfc5ef0daa1cb2363c28d051e1dba3c4c3c70ba11cae2f6877d0ddd1c9e0eb81d902ee071c129824c8f0f0a3438247418bda17bc37f81c506520b3c18c823304621d02358c11d0ea30f3c2ea476d8ba20f041f683c70bb602c41dd470f851a0a4423085e68e131c242f5471384c2097c39a470585221bd23c2c1c30e491ca6111875f8442087c2f885e70a26117a3b9c7730ebe17a424787288ee717a43b985e9091e1e143af87050e2617ac0f38089009e1c3c3b685e90ebe1d8c38287130bd6079c0448409072610142f0846708d2177408a8701029a1d441618235044217c410f82230ead1c3e02d815b07ae0f2c38785da8f0b1db43af85e90f0a125c2f685e90ec610342048393080a17442f0846708d217743be87148f0b1db438287130bd61d7c0f38089009e016c3c2815b080e100c2f086b10bb91dce35e85ee8edb17a43af87050e2617ac0f38089009e1db43b9805b018a1e1c39385dd0bd20da41ae85e10bde14b438e84930e96178a393c7270bde14b4247871c8f0f1e1c1ea85e9091e17a439585ed0bd21e1c3a9875f01121c4c2f5804f03ce1c143b9805b05661d8c3c4825f09fa1b1c2f487870ea61d7c04487130bd6013c0f387050ee6016c11b81dd0ec6087c3bf823506061c0436b85588d8f179c34f83c70bb60a9c37982950d8e17c23c4c5ed05661a7c151472b8e5617ba38ec5e908ce1c7423546bd8a5a12c4247846a8f0f17a424787730f0a1d7c04487130bd6013c0f3870500b617a42e881dd02b617ac2c8878709ee1cd4134855906061dfc3b485db07ae1c3a3c3c5d1031603143b186b30bb6) (.seq (ReplayFast.packedGroup 6 0x18c01747b78d0e1a0434887368f6b188c30c862d0c411ece311862b0c391ec630c86290c411ebe329865b0c9d1c1632986570c991e8e33c867d0ce91a9e33d86768f3b19cc337478f8ce219b23a0c66b0ccd1e4633486648eb7198c32f47ab8cc21972391c6550c9d1c6e328864a8edf191c32046f78c8a18fa390c6430c791c5631c86328eaf18dc31847438c6a18ba372c6250c391d8e30a86108e6f1a3434246ad8c2e184c356860f0c151ab638c86070c011d9e30686088e3317fc2fe47458bde1e6e35a8773841a085439c478389361e0a35ec26509f6178a3afc0f90d66174236bc189005d1ad635a86d70ebe1af42f7835b0e0d1d7e3af86d70e0e1dcc2ef85390d6a1b5c2c985e90d7a123c2f7836109ce1e6c1ff81050ab213d42e8479b8d6a1af42f781250bd2123c36b87810ee206dc04387730bbe14e42c984af0bca1e6c3a286d70bd2123c3c08771036e1c6435a86d70bd212443b3870706b60d9c35685ee8ecf17a424886d70ee6177c1fe87670bba1cdc2f887a90ec613d42e880ff0e0d1d8e3b385dd0ee6177c2f484910f420ff436b87630f521dc427984f509ee06dc2e886e50ee6177c2f484990dae1e040f487a08dcb1de40c686e48e331c2438c86d70bd212640f487808e331af42f780870ee6177c29c84f309ea13dc3bc8195031606343ae805900b610f438c805308ce15541f787010e951d162ac83fb07ea17442ee83cb07a2176c2ea802500320a14046802f019e03223afc5f10e6f1af42f786b50dae0d2c38346d382b200ba35ac6bd0dae164435a86d30f36178404385ef0dae1dcc2ef85e90ec6125c3b387a108d611a4273873703ca1ca429a83750e6217842ee811501fe05340b0823b01ce08d404682070baa1794283874e8d6b17a42f7848f0dae1e6c2f086d30ee6177c2f486b508d21e042ee871902021d7c3a281bd0e711d160f987450e5217ac29e87430f191d7e2f4848f09cd1af635e85e88d431a84375824f0086000a3b1c5e30bd212543924701876e0ee405c85d08ea70a1400c80c88eff0c6438ec5e508a2142414385e48da717a425a85e908da1dcc2ef86d307f217841fe808707ea17741ff86d70bd21c7423785350bde04540a68325095e1dfc2f246d38bd211b436986d70ea61e0438082690e611c0636b85e9095e179425885ef0b2212d4043875309ee155c29985350bba040408a877f064a0f5c0a6479987ae1b8e1e5814f0262176a393c1170e591d4e36986d70b221d4c39386e302121b5c3c087730bbe138c2e487990bd212bc2f286d7010e1e040f987010bd21d8c36b87810ee6177c27187990bd212c42f784af0bca170427186d70e521d7c1a0823d059e05f40bd877902f205dc0b381690bce1da43ab800308be176c2f8824f0b8e04c435083308e0312c438087630ebe08ec11b823d00b601640bd804d0e32001c38a814d00ea1c82393c753010e1b5c3c087730bbe17a425984af095212c42f285ef03761b8c0fb81090e4e1d4c37181090dae1e040fb85e9096217bc25785e5096a021c3b985df022a0b6c3cd87150bd61c2429e85f108ea0e1c02d815b06460c2c0a9831d06560c22393c5dd0a66119c1bb805902b60cec062818b06161e6c36e85d50e4e1b742ea85e90bba14cc36b87730bbe05340a7811b0dee1b5c3b985df09ea1e0c3b785628def1ac41d886f707b20e8c274871b0f26136c2f8471b89aa13642f385f105da0c2438d8317066d1c9e2f5853d08f2158c26784f50746174420c83d9016e0ec437b46af820a1742371c6d70f0217a425785e503761d4c04387730bbe1b8c2f484af0bca12c425a87530d5e1e6c38a46af8bd212c42f781010dae12bc2f284b5010e1dcc2ef85eb0a7a15743cd86af050a1cb2371c5dd0a66119c2ab855d06ee13d429e85d10bd604140f4805902b6062c37186d70ee6177c2ab855d09e61dba38ac6d70f0207a42f781150202021c2f4814d02b60c9402c871908ce14d43bf47538ece17743b985df0f421b5c3c085e9010e07a408087530ec61c04394823504761c542d4872d0226053238ac6d70bd21d4c3b180870e021dcc2ef87a10f0207a43948235047a08e411d87670bba1c542e880ff0e661d4436b87730bbe17a40a6814f022a17bc29685870e4e13cc2c385568e4f1dbc2ae47538dae17a43b385dd0d5a17bc08a8101010e1c542e8879b029a0574372471587aa1b5a3aac57d0a72157a358c0b70ba11dbe29c85f102621de43b746e58e661cb2369c7070dad1e062f184f308951e6e1eb86d78bd2123c2f686d70ee6177c2f4879b0bc216641fc87810ee6177c2f4836306ba0d4c2f785f10a5a1bfa3c0c7810bde0d641a485f10a7210e436983d3079e0f2422184e70baa1d2c1d4812307e2104421846d78bda1b5c2f685e9095e17940df84b10bde1b9425484b3096a1dcc2ef86b10bda17a425785e5037e1b943aa87730bbe1c543be87130ba20fec27e87a90be21e9c2f4877d0ba21d4c3b985df0e260fec27e872703d21ea42f8825704b6021c25885ef095e179437284b506520d0c15982b50e4614cc23387ab0ab61c643ad84e10a820164023870f0f22046409f86eb06691e462f787910dd60c6a3d5c2650e26155a391c5e90bba1c8c38e47278bd614f423c84e10ab11c563aa80870bda17a425785e5037e1b943b985df0546) (ReplayFast.packedGroup 6 0x139c22184bb095a1b22381c5ef107e0fdc1eb8703086a176c2f7869f0d6a083424f872502ca06ec0f686f3058e0b143ac86f90b561ffc3a847038eb21c0c34f83490d6a127c3928165037607b42d186d90f4d1c0e2ca84428f9b17943fb85ef07ae17b434f87cc8e9f177c09d874f05720af438186b30b3e206428f86f48e9f1b142f647e18be220c424f83d70bda1e143ed87e50fbe0aa441380250ec120ee2f2850708a120fe24f86b507ae17b43c2883f0e4a165441d83490bde10942ea87e50fee17940b287e10e561c0a41dc83f093e20ec3d083d70bda0fdc3a7849f0bda1e1435a88410d6a127c39281650b2a17b43c281e304fe1af420b84290fc21c3c0dc828d054d1c3e15385e70ff21c3a35ec5ed04fe1ad424f872502ca16543c285ef0e8a20bc3d38329058e0b1418c87ff05ca16ac2ab86bd0df121062ea841d084a109c2ee85ef0e8a1a7c171831906521e9a3a7c7d30f9b0f3c3ef47e1803209fc16387d70fa11e9e3d385ec907f0f5c2f683530112127c3c286b50f42078c110883f0d6a127c41d87a103c60f5c2f68785011208841a984250baa0fdc2c584210bba00d43f086bd107a17943e6850d0fbd1f8635a87e10aae1f8c2b585690a621d3c0b28201039608fc11a483f8bde080c11a82cf0ea217b413d87a6907b09fc10082a3059e08d241dc6b503de127c1e483d7079e1d6439285db0bda17542d7828f0f0a0d343f282a510731f7c16286f8906f179428087cc906b08a4116873a906713dc35e85ec8f2f0f5c3cb4831805a1ad41eb87c50bda0f3c3e1876103c617540b988310fca0b143ef8165030d20c61eb802d0792176c3ed8831005a0a9414582a890630aa42f7827f0f9d1f7e3ef85e4905f047c2118123084e174a416c6bd04c61d9239bc6830dfa1cdc41682490dcd20b634786810d261a2434247378d1e1a1c34086950e6d20ae13182670fc120a63d1878f0f221eac39186490e421d5c36587630e31209e00c87ba904b15bc412856f082615ca412c42d0745208e15183290635208614781310d7d207e0db8173035120762f381b702e600940d4481b891213a240cc5db0146009406c46c386aa1b0a40bc12901f61d72409c4030a5e155a3b3c025036e1b4a38cc71900021d9c30286008e331d9c3018718902b0e7c40a806700ca204c3d948158cb21c6c37b87150f6a1ec403588138f5e1d5c3248720902305e40be480f896e12c40e18165003209fc0ce87d7042217ea406c33103b60cd2405c2ed05fe1562404c2ed05fe1572403c6c505721ace07e86b2900b132c274480385aa0c3c190480187c60f741f047ff84fe00640ce47fd810200c402c47fb808e01ec02d46cd8276028c36686b28ff3135426383a28fef163c25b84e68feb134426b822f0bf11fce18983150dd91fc61d880930ba91fbe0ff831306351fb605580b88fd709cc18883208fd31c143b7863a8fcf127422647e584fe0a0c34e47e3892e14b42ab47e18bc6128c39a47d98bda1f6435e876504c617443f085ed0fb21af43b282630ba21e0c0e186b502ca1d841e383cd0bb6175401280190f8a05cc35a81e10306021c36b47e18bca1f4c1e687df8f9e144422847dd829a03c40a847db852a0a4c37a47d98bda1f0c0e187970d6a1f143e0876102e61f643e287c30ec205cc3e0857f0bda070c35a81650fb6061c0c582c50fba123c24f849b010e1f543e385dd0bbe14bc29c83f50fbe0a4c2ed83c7078a13fc2ea855f04fe0d9415147df8bda0a94154836506be1f7c2ee85ef0d6a09fc3f085d509761f8c01c83788fc70eb421583e08fc317bc140827f0ade10ac2ea47df89fe157a3eec7610bda069c16287dd0526176c1e285d504fe006415183690fae139a3eec2c503621d842f682a505520da413f84e90baa136c26983c5035200942ed47db8bda17bc1af85ed037e17bc34f82a30f860b1435a81650f821be40c3849b0e1205cc3b047d98bca1f4c3e784510bde14441af83cd07861f64162818702da05ac2e88087020a0ae416186b1029a045408c85dd076202743de87db0142006a3edc01f0f751f662f682a3055606e42f384d30a36117a3ebc4b7097a06723eac101006a01623e9c69f0bde1efc3e647cb8d6a078c02d8059009e00d42ef83f50bb91f162f584870e111f4624f84e68f2f17b43e181c30792176c1e785d50eb21e5c3e7827f00321f440a3814b06d21f140c782c50dae032c06b82a88f8b1f042bd86b50f8a126c3e547c58f8215ec3e286b48fa31f0c3e085ed03860f3c2ea87590f2e1ad413f81650fa20a8c2e086d88fa31f042f681c30af61ad43e882a309360b143e547d18f8217b40e1857b0d6a0a8c16287c48f9f179425b84528f9b179425b874e8f971c2427384e9096e134c2f285e70f9305940b981868f8f021c02780fb00b51f1637c85e5096e1f1427384a10936121c3bc85ea8f8b179c2c284d309d51e5e22085ed0bde0d7c35a83cf0eb21a7c2ea8511022e1e6c3cb82d906320ca415181bf0d391e5e2f7879b0f8617bc1e785d5022e0f4c2e883c90bb617b434f843f0eb20d7c35a81c30f2e0ca415c831905ca1d7c2ef85390f8a157422284fe8f8b0fe429c85810abd1f0e2f1849b08911f0635a84a103c21c223dfc5050a1a143c3df82830502175a3dfc5d9051217d23dec09f00051eee158802e8f73)))) (.seq (.seq (ReplayFast.packedGroup 6 0xc72366c6ed015e1bac3a6831e8e671adc24f87850fc2178434f873305860aba399c11501ee054a37fc837097612dc25e81650df21bfc2f387190ec600ac014807d01061b2c3ab87210c921c8c3d587910f1e1ccc0cc81970e6e19fc3d14733834206cc0d546ff832a1b0a3a9c6b70ebe1f142f887870ea51d7e24f875f0daa16443e0849f0efa1b4435b87850f0e1e4c37f86ab0ee21de40d887328dff1adc3f085e10f0e16443e0849f0f261d4c3ba85df07fa14a435b87870ea616443e0849f0f261f842f0880b065e04c438f475f8be21adc3c285910f8213a43be86d10ee21de40d886ab09b61d7c149871e8ebf1b54399c81d0e3d1dd617e812b065d1d4e24f877d0da21adc3c286d50d6a0cfc1a186f90fa60aba3e0c5b50d6d1df635b849f0efa1cc241cc5eb0f1a0e3423946b78fc2178435a85ed0d6e0f441e585d50bb620e43b880250f861b442be87c1036e1d4c3e7816500321be43ba808b0dad1dd636b81a70fa21dd42bc84ad099213aa3bac07d0106127c25d84b704221f5c27481a104ee13640cb87370cfe20a23a9c5ed10721dc43e181b707aa17443e0857d0da20f2c2ed802507a2175435b87e10bc21ad42f781170ea60d841ad8775093e1c2429386ab09d21de434e84db036206340c7816500320a1440f87330196052406a80b88e6705cc01281b70dae061a3a9c5ed10721dc43e181b70f821b4435b87530bde17b441c83d50ba215f41e585db07a2175435b87e10bc21ad4193818d0f9a1ccc3af82d905ca127c2ee85df080a1bfa3a9c7790f8920e62f683cb0bb60f542e886b70fc217842f8878b0f8620e42c3849f0ea60d5c36685f10fc217842f686b70f860f542e888390f9e1b4424f85870ea60d5c274879f0d6a1fe425d858d09cd1fe61e885d502ca06ec1e585db0f1607840bd81b1031a2074399875f0df61fe42ee85df0d62106c1ec84050a5e024c1f246cd8bd61e8440285df0bce03e401286cc8ea717c43f085e10bda1adc1ea85d1093e0f2c2ed878b0ea617c43f085e10bda1adc3e183d510721f3c368849f0b0e1ad40b281bb0796176c3c5813107a217540f0817b067e063439985dd080a14bc404832f0e521e4a3a9c7a10bbe1d7c07c86cd02ba00a436048398fc217842f885ef069617b41e885d5022e0f2c2ed813107aa174435b849f107217b43f085e10d6e17c42f7834b0da20f542e883d10baa045c1e585db0f1604c435a81e10ea61ad40f085ed0be21f842f083d10baa045c24f86d10dbe0d2c1e585db0f1604c435b85210a4e1bd40db87790452065419f832f02a6103c40547538d3a0a1437c8195064e0cfc0c8818f02a21fbc3a981390e560c540ed83308e570c5409c83348ea71d4c052801d01b11d4e3a9807d0106023c37648398f42177c3af80f902ba054a36ac5e3094611223bfc1db0fea17ac29f84788df71f8408285e08fc7021c0a746d189461dea3c5c78b052e1bd235bc5ed0fc2178435a883307aa0f441e587650ba217542ed82690d6e1f042be87750f9e06ec0b280190ee200943688107072a0ff4202844d0bbe17740518113011a1f8c36786fb0116034406f818d0efe05bc01d80c100111dfe3a9877f0bb6009414b813101b11dfe3bf817503051dfe1b5836d00051f8e0468019017a030c01746d18d6a05940dd857d0f821f842f086d10bd605cc24f87e70f5215640c185df0a76064c07c804f014604a407746b78bda0f542e888330eca09a41e585db07a217543f085e10d6a17c409885910d6e1f3c0b280190fc6041c1fe84050bbe17740518113011a1b3c0ae80d102aa03243bf85050f1614aa3bfc0290276028c06c80df01791f8e2c8849f0fc2178409885d10baa1ad42ab87e30a6214bc2ee80ff02261dfc1ab87d1097a021c0f6803502aa073c0e5477f8ba217542ee808d0fc2178408980ff0d6a1dfc0b080eb01da054c0a680bd0056034c066477f806a039a35bc3d50ba21f841e583d10baa127c2f885db0bc217bc08b834b0d6e041c1fe84050bbe177404686fa8d6f17842f885ef06960f442ea811707aa1744419876504d20f2c2c885db0262097412c86b50dde156435b85e107a217542f781170f36022c0a883250efe081c36a46b789d21e7c3e68325068a1adc0a9807d010603e437585df0a820ccc06e83368d6f04c40a8477587aa17441e585db07a217543f085e10bde045c3ba810707fa10142ef85dd014604a404686cf02ba03440aa87530056179434e8509023a1ada3bac57d0eca1f041e585db07aa17443f085e10da217ac3b8849f02e61ea42ac85df0a7603e402780a302521dd439484db09d11dd60eb81df01dd1f361e885d50bde045c3cd86d50efd1d3e35a85e502ca06ec3a787bf050e17ba3a7c503033a00642ea46ef860a0b942ab47478be20d4c3a386be8f3f1e4c3fa47338ba203fc39947f78fee0bb4178879f0bd51fde17785de8e1b1ad437c85e28fc31d641e783c90bb617543f083d70eb2127c39285ed093e1e1435a870d0b320d4c1a485ef0fee0f3c2f285d504fe1bbc3e882c7101d1c361e4870d0bda0a3c24f87850e9e1ad43e681eb093e1c943ba81c107ae0f4c1e787590bda17442ea87e510721caa3e6c49f0f9a1cbc381849f0e4a1ad40f6883f07ee1bcc2d183d70bda0d542f686b502ca06ec1e487590bb61b6436246f38b1e) (.seq (ReplayFast.packedGroup 6 0x7400180c70d711dfe38885d0901b203419a83310bd6121c3bf47258fc21ad43fe805900b600cc35046ef860a0b94377847f0abd1f863f084a50d6a07b439247e18fc2178435b849f0f0a1b443ec85f106aa1e1c3df85eb0f42177c0958713054a0b0c3c685890e8e174407c814f0116206c3c685890f7e17ac24f87e10bc21b443ec85f10f42177c09586b706aa1e143c38713054a0b0c3a385d101f2053c04588050bce0ae436a80b9015a020c03e80290db6054c37480f90fd91ba616483430d7e0cc40d582f7021a09bc0fd86e901321bb23a3c78d0b121c4c3f085e10da21f642f8849f0f7e1e842ef812b0bd61adc3c383550f0a1d1c3c687830fee1e3435b849f0f0a1b443f085e10fb217c41aa87870e260a9416282c30f7e1e842ef812b0daa1ad407b81530226175437c85e5096e142c22747f78bba14bc2068589093e1efc3d085df0fc2178436887d90be21fdc180855c8e8f1afc3a3881b8fea206a3c6c6b7093e1e1436887e10bc21f642f883550f0e1c4c15282c505820d0c19482c30f7e1e842ef812b0bd61b5435a85ef0e8a1a7c3c687f50efe20e423b8747066a015c40d854d0e661f9c07c817b02fa054c077816d02d6004418b80ad0fd60c8418786a88e671efc3f085e10da21f642f8878d0fea20e42f586b7093e1e142f7871306aa1e1c3d085df02561dfc3a3881b0a9a11dc39985dd080a0a9416185d10dc21db43ee83ad075e00ac2ea811704f6032415d82a28f1b1adc2f7869f0da21d1424f87850fc217843ec85f106aa1e1c38982a506861efc3d085df025617ac35f83310f1a0bec18087a5099e132c26284750232179c02b882b00fa008c15b807890571c643b1861b10561d0c31d876f062a0c4c18887370cfe1e8c414878f07321e443d587049057189c311478d85fa0c043c647138fc2178436887d90be2127c3df87a10bbe04ac2f586b70f0e0d5441987131056174420687930b12204c2ac83010f821f842f086d10fb217c424f87bf0f42177c35b882b0ba21e4c2c487e310660c1c07b88130bb91f8e0958355067a1f8a3e0c32f0fea11dc3b683cd0baa177404d83b28f271adc41586d504ae1f842f086d10fb217c424f87bf0f42177c095878706aa1e142f787450d3e1b8415383290f4a0c6a3dfc6d10fc217843ec87bf0f261f0425e85890fa21ad410182010f9e17ba3e0c6b7093e1e1436887e10bc21f642f883550f0e1f0415282c50daa0d0c3df87750bbe0ff43c98589059e0b1c16586b50ffe022c11a47ff8fa212dc25885e502ca061c3ff85d5104220240e985310399208641083c50bb51efe41a85f08f271b4435b849f0f0a1f842f087d90be20d543c387c1054a17bc16187930fc2178435b86d10fb217c41aa8787093e1e143e082a506861dd42ef83fd0e8a0ca435a85ef0d3e200c37382b90daa1c643b182ed05fe0be43df86fb0daa177c1fe86d10e8a1adc24f87850fc217843ec85f106aa1e1c3e082a506521ad42f7869f10060b1415c83430f062044405817b04861fac188816d05c60b94411880d0f7a1d2405a80028e93156c08b8749022a045c2ea83ad0bb91d2609f8131077e027405980be8df71bec09b832b0262049c09a88230642176c08a811b023204fc16f82e50bba1c0436d87b707e20fbc3f8867f07b20dfc40086a706de1e7436587410eae1d6c31e86530c86196c3a446fb8f7e1f842f086d10fb217c435b83550f0e127c3c287c1054a0b0c37d87e28f2720843df86fb0f26176c3f085e1022e0f142ea4793810e05323d2c5ef06520b0c3f085e10d6e0d5435a831902a20b7c3d247bf8fc2178436887d90be217443ca86b7093e1e1436887e10bc21f642f883550f0e1f0415282c50daa17443c183430e8a0ca435a85ef0d3e200c198831110171ad4408817b02fa05b40b581770d511f063f085e10da21f642f8849f0f82162440587c10d6e127c41585d10fc2178436887d90be21e1c1aa878506860a9c3df87e10bc21f642f886b7079a1e1c34e85d504fe0a9a405c80b04421e4a405c6b7105617442068833093e1f842f086d10fb217c43e0858910161e1c1aa87888f831adc41586d504ae096c3f085e10da21f642f8878706aa127c3c285ef0e8a1a7c15382c306521b8418d87c104560cb4375808302a11f063f085e10da21f642f888330d6e127c389882b0ba2103435a85ef06aa1a7c3a287870f0a0a9c19486e106320b942ad82ff06861e2619781310bb61adc41587888dc31b842e846d18d6e127c3c286d50fc2178435a86d10b221f043e884e90efa1d7c150829f06be0d542f785f1106e12dc25e87090d561dc426d816502e606140d381b1033a009c40f475f8b221f043e8849f09d21df425386d10d6e1e1436a87e10bc21ad43af85eb0f8a1e8440284d1099e17c42ef878702561d4c20784050bba1ccc37f85ee8ea71d7c3e285f1093e1e842ef85910f8213a42f584d10fc2178409586b70f0e1d4c19783010fee133c40287d10efa129c36887850daa1ad42ac84f50ba203e437f87e10bc2127c3af87a10bbe1f142f885910f8213a42f584d102561adc3c38753065e1fdc180855909ea174407c86d50aba0cc43be86d10f0a1ad42f7869f062a0b9415782c306520ae4162814f01721b6c37c807d0bde178435a883b0baa1b7408b808f0122020c36681ff0626) (ReplayFast.packedGroup 6 0x1cfc2ef812b0d86056c19e805b00b21f2c3fe8045009600cc3e287f310191d163b985ef0e221a7c3c387dd0d6a102c20083f9080e17742ef85d105c60f5c3a282ab06520ae43f588030f4e1fb435d86b1015a025c35447a7820602e23eec7730bde1c443f086b5106620b42e8840307f6101c3b285dd0bbe17840f68115010e1f540ad87dc8ee717bc38887e10d6a1dcc3a287a70e32021c3c3869f05560b0c19482b3058a200c3cf880b0f3e1c442f787730e8a1e9c38c869f0f0e0aac15c82b306520b0c3f080870d6a046408a81110236177437685ef0e32045c2ea81150bba1e7c38887730e8a1e9c34f86b50f0e0aac19482b905660d0c3ec87e1010e07b436d87e10d6a07b408c87110d3e1e1c15582b30586021c3708105029e1b0c02c805b026a177c01987f3009a1eb236dc321101a0b7c172812b027e177c02c805b0f5a00e402686db022a177408b811b0baa0eb41f046db8db60ec400287bd01391b6e36d85d08ddb178c3b287830ba2041436186b10172177c3f8875100b21bb401c831310020b9419046ed8bba1f8435a805900b600cc01c800d07c21bb42a387fb00921e62405c7dd029a0c6418d85df020a0c442e887830bc6070c0f6880b02f61eb40e4805c8ea31f8435a81e3007e1eb402f479f8bde1c443b987450f4e1c6434f86b50f0e0aac19488030f3e17bc38c81170ea11e7e18c831b0f860c4435a82e505be0b6438885950d3e1e1c15582c505720b3c15987d90fc2021c0e181ed0f3e1ad40f684870936202c2f5479f8aba1e7c2f8808b0e791e7e274879f0ec61e0c2e285d10d7e041409a87fd00b21c9405c8033015e1fca3b1c7e10d6a07b4043817b101607242f580590a7a03ec2ef47198f4e1dcc3a285ef0e221c643b186b50bc21e1c34f82ab06521b2441783190fde0c6c17183150622177439b841d082a107c33f85d50d4e1e540388081002a084c0188121056a01da3cac79d0f2a1d043a1875b0c761ebc3b786490e0a1c843d587570f221e3c3d1839f0d961b1c03d80810d951b1e3e187110baa1e1c15585e103860f243ef85db0042209a3cac6190c4a187a364c7110bde1dcc3a287a70bc21e1c34f82ab058e165435a844307a60f3c3e183c90ba2175428887df0386176c00c8165033a201c22b85df097212ac36447a78ee617bc38888330eee021c34f882d0eca17440e187a705861e542f787730e221a7c3bb88330eca070c3d382b306860ca412b825b0d6a07b4363825f0bc6097c13084468d8f1e1c3ec80870e8a165436387110f0e021c0a281410efd1b1e18c831b0d8e021c2f78711025603ec378815b064a1c9418d46c785ca1bbc39285df0abe17ac0a18541106a0cba3cac6e10f2a05423b9c5ef0d6a1dcc36387310e211b1e2f787110d3e1c1c3f080870d721b1c35a883b0f06126c38e85c30ef51c762e88781020a070c2e5871d055e1e6c16182b305720b940a787fd00b2016c05c8321026a00cc00687f28f3716442798556907717bc388869f0fc2021c35c86c70d6a178c0e1871d055e200c15982c50e1a05ec41d85d5022e0c6418d81c90622017402c880b01f61eb42ef477b89e61d92398c82d0e611c7638886c706520aba388c7110bda1cbc38e849b0ef51c7638b85d1020a17b438e88370d72021c3cd86e28e3b1ad42f7871d0d6e1cbc2f785ed0d721c5c043873f0fe91c763b986b70e5e1c5c04387f50d6e1cbc2f686b90fc21c5c043879b0e3a13cc3a687170d6e1cbc2f785ed0d72021c3cd81170baa1b8c41d474d829a056c0ca805b0e1a1eb43a685e30fc21ad42f68717010e1ae402c803300b61ff42f7879b0ff601343f9831b064a0c9c0ab81310bb61da40db87788e3b1d9c3b286b70e5e17bc2f686b90fc21c5c043879b0d6a1c742f785ed0e4e1c5a38ec14d02b6065419280590ffa016c386871d0d6a00cc2f785ed0b221ae43cd831906360b6416f81c90d421e14243853d0ab11e160bf81770bd51cfe3f080870d6a0fd42ee873f0fa91fd62ef812b029e1c5c09586b70bde17b435c87e1010e1ad40ad833d00b21ff402d87c70066012c02280510bd61f143cc87f3090e0c0423b87f506651b8e38681950dc51eb62f584870f591ade2f68717020a1cc235cc6b503e207b43c04767893611323ccc5eb08e611f423a479b8fc217b435a88330f36163441b87990ece1ad41018205040217bc2f2850108a91d9e25e8171041e07f41eb83d507a20f2c3b284e709d617842e885d50bb607b40dd847d010e041400c81310f161b043b385eb02b606543b888350d4a016c0c181d50fc2021c35a86b9065e043c19d86b700b2016c3fd800b00661bb235bc339005d1ae6197833d02ad1e662f6879b106e163441987e10d6a1e642f6879b106e20cc35a83d707aa0f441e587650bc217442ea85db03da021c12c825d020a0064098878b0d821d9c0ad833d0ee21dfa3ccc3d707aa0f441e587650bc217442ea85db03da021c082801902621e2c3cc815b034a0cf43b387d50d7214043a746b98bce1dc439d85dd098e1354406852f0d72106c2b285708d73209425684bb07451dfe392880c8f3717bc3cd87e10d6a20cc3b281ed0bde17b438b80870efe096412e810507a20f2c3cc85d50bb6056c0af8325022e04c43c5872500b21f3418d803305aa09d435c80a5014e1aa235cc0d901b6))) (.seq (ReplayFast.packedGroup 6 0x1774085834b06ae0d5409e83f5080617bc2f685df0ba220dc1e585db0f161f1c05185eb100a1ae441984f30d4606343864805890e201427385e70a3a12dc25e88190a56068c3a7469d8f861b0c2cb869d0d6a1f0c0f686c30fb61784043834b06aa17bc2f688370ef60f441e585d50bb600643ea8835106613cc291870d0dea009436b48358d861f6c2f083550bda0f2c2ed878b069617bc41b83d10baa00643bd8351010e1f0c2cb85dd0a5e155c24385eb106a1f840d787b9103a009422d873b0a42137c26384d510491f8636187db0bc20d2c2f783550bda0f541e885dd0fc217443f883b48fc314bc2e887e1020a0f2c2ed87c70e6e0f6420d83e48e6f021c35a87c303da1cdc33f86a70f3a1d043ad805b0ff601643fe804d006600e435683e10e3610b440a469d8be21d840db87590bc2021c3ec83d507a20f2c2e885d50bb6041401287c502b61ee400c88370d3a1ce42f7852106b6205c3ae85df026614e42ba84df0a4e1ea23e2c7e10eb217843ec83d50ba2041404387c50d6a1f0c0f687370cfe1a9c3ce87410eb6016c02c804d006620c435683a107362052418c7e10d6a1ff402d805910621f843fd8045009217ac3cc85430bbd20c6019871b0d591d663e18761036e0f5c1e783c90eb217b42ea85db10620a4c01287e50552209c3ef47d58fc21f6c2f086c306aa17b41ea85d1020a0f442ea813d010e1ad43e181ed0faa044c0ad81548fb71ad43e181ed0d86165c1eb83cf07921d642f685d50bb61f6c0e1834906a61f9415485ef0fbe0b1c162880f0d4a1c323e3c5df0d860d542f686b90fc21f1c02782fd01ea04ec05180ee8ef720dc0dd877b0bc51c6e39b867f0d4e1e743a0875b0e360e741cb87230f561ec2391c7230c921c843ab86e50f621ecc3a18067073a1fa238dc7370cfe1a9c3ce87410eb6196438d86f70e2a1ed43d9879107321eaa3c8c7230c921c843ab879107321ec23c8c7230c921c843ab86e50f661d0c03587e88f571d5c3d587210f2219243c787af00da1e8a39bc6830e6e1bf4123824b0dce1eda361c7e10d8617c43aa876b0eee1d5436185f10fc21ad435c87070d721f843bb87550d8617c435a8833106e1dc43e28765036a05940b987590bc2021c08587670f951c1e41b87710f8a06d4383808702161f2c0c5870d09361f243c0476b8fb217843b587070bda17843aa882d080e17423b5c83108160fe420387c50bbe17443b587ca8eef1ddc36185f10fb21f843aa87770216021c2f786c30be21f143e5815b0dba1f843bb80870eaa042c36185f10f8a1f2c0ad85ef08020fe42ee85df022a055c094871e8dbb1b7439647558eaa1b0c2f8872f0eee1eec3cb87d9106e1ae43f080870d6a13d427985d10e1a04140ca818b031a053402c86b10faa00e42ee852f085e1fc41f047558d8617c439787770f761e5c3ec8771106e06d43e286b90fc2021c35a876502e605940c3819503161f543e385dd0bbe14bc29c87550212016c02983d50796053c3a5843d07dd1eee35a87d9106e20cc3b281650f8a1dc40b981b50d721d9c35a87d910661f1435c87e1010e1f543e385dd0bbe14bc3dd87548ecf062c3b381828eef1b0c2f885e1079e17541e485db0e0e17b43f2875910621d843ef8025037e209c151472f8d8617c43f0872f0eee021c3ec86b90f8a1dc4398871709ea13cc2e885e3020a06dc0b987cd0ef206540c5814f0f8e016c02985df0a7210f41f783b90e951f36279826b0d4606340be47178d8617c43bb87d90ee21f1435c872f0eca06dc38b86c30be21ddc3ec85ef0f9a1a7c3b88765036e1f142be86b90fc21cbc0c5818d058a1f1c15785df053a0a4c29c85db08761c0426685370ae91c062ba84d90e0217ac02983888e030fbc38083b70d5d1f3636185f10f8a1ddc3ec87710eca06dc35c872f0e2e1cc436185f10eee1f6404381950f9a1ddc2f787270bd91f361ea86af02991c5e3b387788e631b0c2f887970eef1cbc2f786c30be2178441887070bda1a7c1e485db0f860f3c3b087df0fb6070c2ea8025104e0aaa397c6c30be21cbc3bb87310fb11cbe39787170f7617b238bc717010e17b42f786c30be20f541e885d10baa041436e815b064a1f342be86b90fc220cc35a82e50dde1d542f587c70bbd1eee1ea85d109ee09a43b246c38d861eec3b987110fc21ad43eb80870f0e1b043e982b3058e0b143e187cf038607b40b286f90faa1e0c24d85dd10020f3c2e085bf0baa09fc00c819d0b1e12f427348018fc2174408287730a5e021c3dd86b505860acc15c814d0faa016405b842f00721fc440046c38bbe1b043eb80fb010e1c443dd87870fa60b0c36187bb0e221f0c1e983c90386174440385da8d831c443eb80870ee620dc1eb83d507a20f2c29285d10baa176c37a810500321b040dc80250da51f5e3dd87730e221ad42f0858b0f0e0f3c2ea87e50e0e1f4c16382c50f861f7c0e181ed02ca006438687d70936139c2788089044e20f23ddc8330eca1c440e1882d0ba21e1c3bb80870ee60f341ea83c70f9e17543ec85db0a3e1f9400c86f5054e00943dd47d3854a0aac0df87d28ee71c443f086b50bde1dcc3ee87870d3e1d142f0808702161cfc0f881ed03c600fc35c87350bd60aac2a782b30f32017c3a883850e16177a39fc7e10ee61d142f0810b0e22021c3c385ef0d6a) (.seq (ReplayFast.packedGroup 1 0x17442ea85db004a1ee400c8013002a179441b87390bde12ac40b875d0bbe04bc1fa871b0bba1b3c05286ac8d871a743e186c30b2e17c43ed87d50bc2) (ReplayFast.packedGroup 0 0x1f0c34e86c30ec21d643e281b70bc2056c06280870fb2042c1ea83d10796)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
end C6R7Literal

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,12,48,7] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,7] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

-- Exact projection of a proven clause under occupancy facts that falsify all removed literals.
def prune (m cut : Nat) : Nat := m ^^^ (m &&& cut)
theorem pruneSound {f : Nat → Bool} {m cut : Nat}
    (h : Replay.Sat f m)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    Replay.Sat f (prune m cut) := by
  obtain ⟨i,hi,e⟩ := h
  have a : cut.testBit i = false := by
    cases eq : cut.testBit i
    · rfl
    exact (hf i eq e).elim
  exact ⟨i,by simp [prune,Nat.testBit_xor,Nat.testBit_and,hi,a],e⟩

theorem evensSub : ∀ (xs : List Nat) a, a ∈ evens xs → a ∈ xs
  | [], a, h => by simp [evens] at h
  | [x], a, h => by simpa [evens] using h
  | x::y::t, a, h => by
    simp only [evens,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (evensSub t a h))
theorem mkClaims {f : Nat → Bool} (depth : Nat) (xs : List Nat) (nonempty : xs ≠ [])
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 16 a)) :
    Replay.Claims f (mkStore depth xs) := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a t => exact h a (by simp)
  | succ depth ih =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a xs =>
      cases xs with
      | nil => exact h a (by simp)
      | cons b t =>
        change Replay.Claims f (mkStore depth (evens (a::b::t))) ∧ Replay.Claims f (mkStore depth (evens (b::t)))
        constructor
        · apply ih
          · simp [evens]
          · intro v hv; exact h v (evensSub _ v hv)
        · apply ih
          · cases t <;> simp [evens]
          · intro v hv; exact h v (List.mem_cons_of_mem a (evensSub _ v hv))
end C6Projection
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t =>
    let dst := Replay.readBits 16 t.2
    let delta := t.1.val ^^^ dst
    decide (t.1.good root) && (((delta &&& cut) == delta) && (prune t.1.val delta == dst))
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem cutSub {f : Nat → Bool} {delta cut : Nat} (hh : delta &&& cut = delta)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    ∀ k, delta.testBit k = true → f (k/2) ≠ (k%2 == 0) := by
  intro k hk
  apply hf k
  have e := congrArg (fun n => n.testBit k) hh
  simpa only [Nat.testBit_and,hk,Bool.true_and] using e
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 16 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨subset,eq⟩ := Bool.and_eq_true_iff.mp rest
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) (cutSub (beq_iff_eq.mp subset) hf)
theorem satPow {f : Nat → Bool} {k : Nat} (h : Replay.Sat f (2^k)) :
    f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,e⟩ := h
  have same : i = k := by simpa [Nat.testBit_two_pow, eq_comm] using hi
  subst i
  exact e
end C6Projection

namespace C6R7OldProjected
open C6R7Literal
def cut : Nat := 0x10000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000204045a0005045800020005080655580000000800000004000100040a060508
private def unitRule0 : DonorSeed.Rule := (.pin 0 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood0 : DonorSeed.Rule.good C6Projection.root unitRule0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune0 : C6Projection.prune unitRule0.val 0x0 = 2^2 := by decide +kernel
private def unitRule1 : DonorSeed.Rule := (.pin 0 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood1 : DonorSeed.Rule.good C6Projection.root unitRule1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune1 : C6Projection.prune unitRule1.val 0x0 = 2^130 := by decide +kernel
private def unitRule2 : DonorSeed.Rule := (.pin 12 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood2 : DonorSeed.Rule.good C6Projection.root unitRule2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune2 : C6Projection.prune unitRule2.val 0x0 = 2^26 := by decide +kernel
private def unitRule3 : DonorSeed.Rule := (.pin 12 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood3 : DonorSeed.Rule.good C6Projection.root unitRule3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune3 : C6Projection.prune unitRule3.val 0x0 = 2^154 := by decide +kernel
private def unitRule4 : DonorSeed.Rule := (.pin 48 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood4 : DonorSeed.Rule.good C6Projection.root unitRule4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune4 : C6Projection.prune unitRule4.val 0x0 = 2^98 := by decide +kernel
private def unitRule5 : DonorSeed.Rule := (.pin 48 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood5 : DonorSeed.Rule.good C6Projection.root unitRule5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune5 : C6Projection.prune unitRule5.val 0x0 = 2^226 := by decide +kernel
private def unitRule6 : DonorSeed.Rule := (.pin 7 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood6 : DonorSeed.Rule.good C6Projection.root unitRule6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune6 : C6Projection.prune unitRule6.val 0x0 = 2^16 := by decide +kernel
private def unitRule7 : DonorSeed.Rule := (.pin 7 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood7 : DonorSeed.Rule.good C6Projection.root unitRule7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune7 : C6Projection.prune unitRule7.val 0x0 = 2^144 := by decide +kernel
private def unitRule8 : DonorSeed.Rule := (.cycle [1, 33, 65, 97])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood8 : DonorSeed.Rule.good C6Projection.root unitRule8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune8 : C6Projection.prune unitRule8.val 0x8000000000000000800000000000000000000000000000008 = 2^67 := by decide +kernel
private def unitRule9 : DonorSeed.Rule := (.cycle [8, 24, 72, 88])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood9 : DonorSeed.Rule.good C6Projection.root unitRule9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune9 : C6Projection.prune unitRule9.val 0x200000002000000000000000000000000000000020000 = 2^49 := by decide +kernel
private def unitRule10 : DonorSeed.Rule := (.up 65 [81, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood10 : DonorSeed.Rule.good C6Projection.root unitRule10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune10 : C6Projection.prune unitRule10.val 0x8000000000000000800000000000000000000000000000008 = 2^163 := by decide +kernel
private def unitRule11 : DonorSeed.Rule := (.up 72 [71, 88, 8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood11 : DonorSeed.Rule.good C6Projection.root unitRule11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune11 : C6Projection.prune unitRule11.val 0x200000002000000000000000000000000000000020000 = 2^143 := by decide +kernel
private def unitRule12 : DonorSeed.Rule := (.up 72 [70, 88, 8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood12 : DonorSeed.Rule.good C6Projection.root unitRule12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune12 : C6Projection.prune unitRule12.val 0x200000002000000000000000000000000000000020000 = 2^141 := by decide +kernel
private def unitRule13 : DonorSeed.Rule := (.up 72 [68, 88, 8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood13 : DonorSeed.Rule.good C6Projection.root unitRule13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune13 : C6Projection.prune unitRule13.val 0x200000002000000000000000000000000000000020000 = 2^137 := by decide +kernel
private def unitRule14 : DonorSeed.Rule := (.up 72 [80, 88, 8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood14 : DonorSeed.Rule.good C6Projection.root unitRule14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune14 : C6Projection.prune unitRule14.val 0x200000002000000000000000000000000000000020000 = 2^161 := by decide +kernel
private def unitRule15 : DonorSeed.Rule := (.up 72 [88, 104, 8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood15 : DonorSeed.Rule.good C6Projection.root unitRule15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune15 : C6Projection.prune unitRule15.val 0x200000002000000000000000000000000000000020000 = 2^209 := by decide +kernel
private def unitRule16 : DonorSeed.Rule := (.up 97 [98, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood16 : DonorSeed.Rule.good C6Projection.root unitRule16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune16 : C6Projection.prune unitRule16.val 0x800000008000000000000000800000000000000000000000000000000 = 2^197 := by decide +kernel
private def unitRule17 : DonorSeed.Rule := (.up 97 [99, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood17 : DonorSeed.Rule.good C6Projection.root unitRule17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune17 : C6Projection.prune unitRule17.val 0x800000008000000000000000800000000000000000000000000000000 = 2^199 := by decide +kernel
private def unitRule18 : DonorSeed.Rule := (.up 97 [101, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood18 : DonorSeed.Rule.good C6Projection.root unitRule18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune18 : C6Projection.prune unitRule18.val 0x800000008000000000000000800000000000000000000000000000000 = 2^203 := by decide +kernel
private def unitRule19 : DonorSeed.Rule := (.up 97 [105, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood19 : DonorSeed.Rule.good C6Projection.root unitRule19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune19 : C6Projection.prune unitRule19.val 0x800000008000000000000000800000000000000000000000000000000 = 2^211 := by decide +kernel
private def unitRule20 : DonorSeed.Rule := (.up 113 [114, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood20 : DonorSeed.Rule.good C6Projection.root unitRule20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune20 : C6Projection.prune unitRule20.val 0x800000008000000000000000000000008000000000000000000000000 = 2^229 := by decide +kernel
private def unitRule21 : DonorSeed.Rule := (.up 113 [115, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood21 : DonorSeed.Rule.good C6Projection.root unitRule21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune21 : C6Projection.prune unitRule21.val 0x800000008000000000000000000000008000000000000000000000000 = 2^231 := by decide +kernel
private def unitRule22 : DonorSeed.Rule := (.up 113 [117, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood22 : DonorSeed.Rule.good C6Projection.root unitRule22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune22 : C6Projection.prune unitRule22.val 0x800000008000000000000000000000008000000000000000000000000 = 2^235 := by decide +kernel
private def unitRule23 : DonorSeed.Rule := (.up 113 [121, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood23 : DonorSeed.Rule.good C6Projection.root unitRule23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune23 : C6Projection.prune unitRule23.val 0x800000008000000000000000000000008000000000000000000000000 = 2^243 := by decide +kernel
private def unitRule24 : DonorSeed.Rule := (.pair 16 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood24 : DonorSeed.Rule.good C6Projection.root unitRule24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune24 : C6Projection.prune unitRule24.val 0x8000000000000000000000000000000000000000000000000 = 2^35 := by decide +kernel
private def unitRule25 : DonorSeed.Rule := (.hole 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood25 : DonorSeed.Rule.good C6Projection.root unitRule25 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune25 : C6Projection.prune unitRule25.val 0x40000000000000000000000000000000400 = 2^522 := by decide +kernel
private def unitRule26 : DonorSeed.Rule := (.hole 8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood26 : DonorSeed.Rule.good C6Projection.root unitRule26 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune26 : C6Projection.prune unitRule26.val 0x4000000000000000000000000000000040000 = 2^530 := by decide +kernel
private def unitRule27 : DonorSeed.Rule := (.hole 16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood27 : DonorSeed.Rule.good C6Projection.root unitRule27 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune27 : C6Projection.prune unitRule27.val 0x40000000000000000000000000000000400000000 = 2^546 := by decide +kernel
private def unitRule28 : DonorSeed.Rule := (.capc true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood28 : DonorSeed.Rule.good C6Projection.root unitRule28 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune28 : C6Projection.prune unitRule28.val 0x0 = 2^1961 := by decide +kernel
private def unitRule29 : DonorSeed.Rule := (.stayc true 31 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood29 : DonorSeed.Rule.good C6Projection.root unitRule29 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune29 : C6Projection.prune unitRule29.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1941 := by decide +kernel
private def unitRule30 : DonorSeed.Rule := (.stayc true 30 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood30 : DonorSeed.Rule.good C6Projection.root unitRule30 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune30 : C6Projection.prune unitRule30.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1921 := by decide +kernel
private def unitRule31 : DonorSeed.Rule := (.stayc true 29 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood31 : DonorSeed.Rule.good C6Projection.root unitRule31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune31 : C6Projection.prune unitRule31.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1901 := by decide +kernel
private def unitRule32 : DonorSeed.Rule := (.stayc true 28 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood32 : DonorSeed.Rule.good C6Projection.root unitRule32 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune32 : C6Projection.prune unitRule32.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1881 := by decide +kernel
private def unitRule33 : DonorSeed.Rule := (.stayc true 27 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood33 : DonorSeed.Rule.good C6Projection.root unitRule33 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune33 : C6Projection.prune unitRule33.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1861 := by decide +kernel
private def rows0 : List C6Projection.Row := [((.up 1 [2, 3, 65]), 0x3805),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x40803004),
((.up 2 [1, 10, 18]), 0x940a805),
((.up 2 [1, 10, 34]), 0x1140a805),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x8204404805006005),
((.up 3 [1, 7, 11]), 0x5c07807),
((.up 3 [1, 11, 19]), 0x9c0b807),
((.up 3 [1, 11, 35]), 0x11c0b807),
((.up 3 [1, 19, 35]), 0x11c13807),
((.up 6 [8, 2, 22]), 0xb406805),
((.up 6 [8, 14, 22]), 0xb40e80d),
((.up 6 [8, 14, 38]), 0x1340e80d),
((.up 6 [8, 22, 38]), 0x1341680d),
((.low 6 [5, 2, 14, 22, 38, 70]), 0x8604c05807006804),
((.up 7 [8, 3, 23]), 0xbc07807),
((.up 7 [8, 3, 39]), 0x13c07807),
((.up 7 [8, 15, 23]), 0xbc0f80f),
((.up 7 [8, 15, 39]), 0x13c0f80f),
((.up 7 [8, 23, 39]), 0x13c1780f),
((.up 8 [7, 6, 72]), 0x780d),
((.up 8 [7, 16, 72]), 0x1080f),
((.up 8 [6, 16, 72]), 0x1080d),
((.up 8 [16, 40, 72]), 0x28821),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x1100a00800700c),
((.up 10 [12, 14, 42]), 0x1540e815),
((.up 10 [12, 2, 42]), 0x1540a805),
((.up 10 [12, 26, 42]), 0x1541a815),
((.up 10 [12, 26, 74]), 0x2541a815),
((.up 10 [12, 42, 74]), 0x2542a815),
((.up 10 [2, 26, 42]), 0xaa0d40a805),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a0540680700a804),
((.cycle [10, 12, 42, 44]), 0x1642a815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 3]), 0x7c0b807),
((.up 11 [12, 15, 27]), 0xdc0f817),
((.up 11 [12, 15, 43]), 0x15c0f817),
((.up 11 [12, 15, 75]), 0x25c0f817),
((.up 11 [12, 3, 27]), 0xdc0b807),
((.up 11 [12, 3, 43]), 0x15c0b807),
((.up 11 [12, 27, 43]), 0x15c1b817),
((.up 11 [12, 27, 75]), 0x25c1b817),
((.up 11 [12, 43, 75]), 0x25c2b817),
((.cycle [11, 12, 43, 44]), 0x1642b817),
((.cycle [11, 12, 75, 76]), 0x2644b817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x8c0980b00e010014),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x8c0980b00e010016),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x8c0980b00800b014),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x8c0980700800b014),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x8c0580700800b014),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0xf81d),
((.up 13 [14, 29, 77]), 0x1d81d),
((.up 13 [14, 45, 77]), 0x2d81d),
((.up 13 [15, 29, 77]), 0x1d81f),
((.up 13 [29, 45, 77]), 0x2d83b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x11a0b40e80f01c),
((.cycle [13, 14, 77, 78]), 0x4e81d),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 30]), 0xf40e815),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 12, 8]), 0x1081f),
((.up 16 [15, 8, 32]), 0x1041081f),
((.up 16 [15, 8, 48]), 0x1841081f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 16 [14, 12, 8]), 0x1081d),
((.up 16 [14, 8, 32]), 0x1041081d),
((.up 16 [14, 8, 48]), 0x1841081d),
((.up 16 [12, 8, 32]), 0x20821),
((.up 16 [12, 8, 48]), 0x30821),
((.up 16 [8, 32, 48]), 0x18420821),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 2, 50]), 0xca0a412805),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x490520640680b012804),
((.endpt 17 0), 0x92903),
((.endpt 17 5), 0x9290d),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x4985306606c0b813806),
((.endpt 18 0), 0x93903),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x940a80d00e014824),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x940a80d00e014826),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x940a80d00a413024),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x940a80700a413024),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x940680700a413024)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.endpt 19 1), 0x94905),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x4b05606c0780b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x4b05606c0780b41500c),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x4b05603c05a0a81200c),
((.endpt 21 7), 0x96911),
((.endpt 21 19), 0x96929),
((.up 23 [21, 19, 31]), 0x7e0bc15827),
((.up 23 [21, 19, 55]), 0xde0bc15827),
((.up 23 [21, 7, 55]), 0xde0bc1580f),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x4b85706e07c0bc1300e),
((.low 23 [24, 21, 19, 31, 55, 87]), 0x4b85706e07c0bc15026),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 19), 0x97929),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x990b20e40e81b033),
((.endpt 24 12), 0x9991b),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.cycle [27, 28, 31, 32]), 0x820fc1c837),
((.cycle [27, 31, 59, 63]), 0xfe1dc1f837),
((.endpt 26 11), 0x9b919),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x1041c837),
((.up 28 [27, 20, 12]), 0xe41b829),
((.up 28 [26, 32, 20]), 0x820e41a829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 28 [26, 32, 12]), 0x1041c835),
((.up 28 [26, 20, 12]), 0xe41a829),
((.up 28 [32, 20, 12]), 0x1041c829),
((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0x1e420839),
((.up 28 [32, 12, 92]), 0x2e420839),
((.up 29 [30, 13, 61]), 0x1ec1e83b),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.cycle [30, 32, 62, 64]), 0x1021f42083d),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 23, 95]), 0x17e1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.cycle [31, 32, 63, 64]), 0x1021fc2083f),
((.up 32 [31, 30, 28]), 0x820fc1e839)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [30, 64, 96]), 0x1822042083d),
((.up 32 [28, 16, 64]), 0x1021041c821),
((.up 32 [16, 64, 96]), 0x18220420821),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500600800820f01c020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x500600800820f81c020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x500600800820f81e020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x500600800820f81e038),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x5006004107c0f01c020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5004004107c0f01c020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 22), 0xa092f),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 42]), 0xaa13424845),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.up 34 [36, 42, 50]), 0xca15424845),
((.up 34 [36, 42, 2]), 0xaa12422805),
((.up 34 [38, 42, 2]), 0xaa13422805),
((.cycle [34, 38, 42, 46]), 0xba15426845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x520640680b014024844),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x520640680b014024846),
((.low 36 [35, 34, 44, 52, 4, 100]), 0x520640680b012423044)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.low 36 [35, 34, 40, 52, 4, 100]), 0x520640680a012423044),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x520640580a012423044),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x520340580a012423044),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 26), 0xa4937),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.up 38 [37, 34, 46]), 0xba13425845),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.endpt 37 22), 0xa692f),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.endpt 38 11), 0xa7919),
((.endpt 38 35), 0xa7949),
((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0x1442784d),
((.up 40 [39, 36, 8]), 0x14427849),
((.up 40 [39, 56, 8]), 0x1c42884f),
((.up 40 [38, 36, 8]), 0x14426849),
((.up 40 [38, 48, 8]), 0x1842884d),
((.up 40 [38, 56, 8]), 0x1c42884d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 40 [36, 48, 8]), 0x18428849),
((.up 40 [36, 56, 8]), 0x1c428849),
((.up 40 [48, 56, 8]), 0x1c430851),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x1520e41682a053),
((.up 42 [34, 58, 10]), 0xea15422815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x2a83503a05c0b015422014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x2a83503a05c0b015429044),
((.endpt 41 31), 0xaa941),
((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [41, 35, 59]), 0xee15c29847),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 26), 0xab937),
((.up 44 [43, 42, 36]), 0xb215c2a849),
((.up 44 [43, 42, 12]), 0x1642b855),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 12]), 0x1842c857),
((.up 44 [43, 36, 12]), 0x1642b849),
((.up 44 [42, 48, 12]), 0x1842c855),
((.up 44 [42, 36, 12]), 0x1642a849),
((.up 44 [42, 60, 12]), 0x1e42c855),
((.up 44 [42, 12, 108]), 0x3642c855),
((.up 44 [48, 36, 12]), 0x1842c849),
((.up 44 [48, 60, 12]), 0x1e430859),
((.up 44 [36, 60, 12]), 0x1e42c849),
((.up 45 [46, 61, 13]), 0x1ec2e85b),
((.up 45 [37, 61, 13]), 0x1ec2d84b),
((.up 46 [45, 42, 38]), 0xba16c2a84d),
((.up 46 [45, 42, 62]), 0xfa1742d855)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 46 [48, 42, 38]), 0xc21742a84d),
((.up 46 [48, 42, 62]), 0xfa1842e855),
((.up 46 [48, 42, 110]), 0x1ba1842e855),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [42, 38, 62]), 0xfa1742a84d),
((.up 46 [42, 38, 14]), 0xba1542681d),
((.up 46 [42, 38, 110]), 0x1ba1742a84d),
((.up 46 [42, 62, 14]), 0xfa1742a81d),
((.up 46 [42, 62, 110]), 0x1ba1f42e855),
((.up 46 [38, 62, 14]), 0xfa1742681d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.low 46 [45, 48, 42, 38, 14, 110]), 0x2b83703005d0b41502601c),
((.endpt 45 12), 0xae91b),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 15]), 0xfe17c2b81f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.up 48 [47, 46, 112]), 0x1842f85d),
((.up 48 [46, 16, 112]), 0x1842e821),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 11), 0xb0919),
((.endpt 47 19), 0xb0929),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 41), 0xb0955)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 49 [50, 51, 113]), 0x33865),
((.up 49 [50, 53, 113]), 0x35865),
((.up 49 [50, 57, 113]), 0x39865),
((.up 49 [51, 53, 113]), 0x35867),
((.up 49 [51, 57, 113]), 0x39867),
((.up 49 [53, 57, 113]), 0x3986b),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x1620e41a833064),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 40), 0xb1953),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x5983b06e0d019c23026),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.up 53 [54, 55, 49]), 0x1bc3686b),
((.up 53 [49, 61, 37]), 0x1ec3584b),
((.up 53 [49, 61, 21]), 0x1ec3582b),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.cycle [54, 56, 62, 64]), 0x1021f43886d),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.up 56 [55, 64, 120]), 0x1e22043886f),
((.up 56 [54, 64, 120]), 0x1e22043886d),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x5c0780800e21b034050),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x5c0780800e21b834050),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x5c0780800e21b836050),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x5c0780710dc1b034050),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x5c0780800e21b836068),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x5c0400710dc1b034050),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.endpt 55 26), 0xb8937),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 41), 0xb8955),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 50), 0xb8967),
((.up 57 [58, 61, 49]), 0x1ec3a873),
((.up 58 [57, 62, 42]), 0xfa1d439855),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 42]), 0xfa1e43a855),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 50, 42]), 0xfa1d432855),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 42, 26]), 0xfa1d42a835),
((.up 58 [62, 42, 122]), 0x1ea1f43a855),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 60, 50, 42, 26, 122]), 0x2e83d03c0750e41902a034),
((.endpt 57 0), 0xba903),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.up 60 [58, 52, 124]), 0x1e43a869),
((.up 60 [52, 28, 124]), 0x1e434839),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
((.endpt 59 11), 0xbc919),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 55), 0xbe971),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 7), 0xbf911),
((.endpt 62 11), 0xbf919),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 61), 0xbf97d),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [62, 60, 56]), 0x1021f43c871),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [62, 56, 48]), 0x1021f438861),
((.up 64 [62, 56, 32]), 0x1021f438841),
((.up 64 [62, 48, 32]), 0x1021f430841),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.low 64 [63, 62, 60, 56, 48, 128]), 0x3004004087e0f81e038060),
((.endpt 63 0), 0xc0903),
((.up 74 [76, 78, 90]), 0x16a2744c895),
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [76, 106, 10]), 0x1aa2644a815),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 76, 78, 66, 106, 10]), 0xd41382604a814),
((.low 74 [73, 76, 78, 66, 90, 10]), 0xb41382604a814),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 91]), 0x16e27c4c897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [79, 91, 11]), 0x16e27c4b817),
((.up 75 [79, 107, 11]), 0x1ae27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [76, 73, 79, 67, 107, 11]), 0xd613c2604b816),
((.low 75 [76, 73, 79, 67, 91, 11]), 0xb613c2604b816),
((.cycle [75, 76, 107, 108]), 0x1b235c4c897),
((.up 76 [75, 74, 12]), 0x2644b895),
((.up 76 [75, 92, 12]), 0x2e44c897),
((.up 76 [74, 92, 12]), 0x2e44c895),
((.cycle [76, 92, 108, 124]), 0x3645c899),
((.up 77 [78, 79, 13]), 0x4f89d),
((.up 77 [78, 93, 13]), 0x5d89d),
((.up 77 [78, 109, 13]), 0x6d89d),
((.up 77 [79, 93, 13]), 0x5d89f),
((.up 77 [79, 109, 13]), 0x6d89f),
((.up 77 [93, 109, 13]), 0x6d8bb),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x1b42e84f09c),
((.up 78 [77, 74, 94]), 0x2f44e895),
((.up 78 [77, 74, 110]), 0x3744e895),
((.up 78 [77, 94, 110]), 0x3745e89d),
((.up 79 [77, 75, 111]), 0x37c4f897),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x1682b052824),
((.low 82 [81, 84, 86, 66, 114, 18]), 0x1582a052824),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x16c2b853826),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x15c2a053826),
((.up 84 [83, 116, 20]), 0x1d22a453829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.low 84 [83, 82, 92, 68, 116, 20]), 0x740b815229852028),
((.up 86 [88, 118, 22]), 0x3b45682d),
((.up 88 [87, 86, 72]), 0x578ad),
((.up 88 [87, 84, 72]), 0x578a9),
((.up 88 [87, 96, 72]), 0x608af),
((.up 88 [87, 72, 120]), 0x788af),
((.up 88 [86, 84, 72]), 0x568a9),
((.up 88 [86, 96, 72]), 0x608ad),
((.up 88 [86, 72, 120]), 0x788ad),
((.up 88 [84, 96, 72]), 0x608a9),
((.up 88 [84, 72, 120]), 0x788a9),
((.up 88 [96, 72, 120]), 0x788c1),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.up 89 [91, 93, 25]), 0x1762dc59833),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.up 92 [91, 90, 124]), 0x2e45b8b5),
((.up 92 [91, 96, 76]), 0x1822e45b899),
((.up 92 [91, 96, 124]), 0x3045c8b7),
((.up 92 [91, 84, 124]), 0x2e45b8a9),
((.up 92 [91, 76, 124]), 0x2e45b899),
((.up 92 [91, 124, 28]), 0x2e45b839)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 92 [90, 96, 124]), 0x3045c8b5),
((.up 92 [90, 84, 124]), 0x2e45a8a9),
((.up 92 [90, 76, 124]), 0x2e45a899),
((.up 92 [96, 84, 124]), 0x3045c8a9),
((.up 92 [96, 76, 124]), 0x3045c899),
((.up 92 [96, 124, 28]), 0x3045c839),
((.up 92 [84, 76, 124]), 0x2e454899),
((.up 92 [76, 124, 28]), 0x2e44c839),
((.up 93 [94, 89, 77]), 0x2f45d8b3),
((.up 93 [94, 77, 125]), 0x3ec5e8bb),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 90, 86]), 0x17a2ec5a8ad),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 96 [92, 88, 32]), 0x3045c841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 96 [88, 128, 32]), 0x40460841),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x800c117c2f05c040),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a064848),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x36064848),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x1d036064848),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0c9),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x1d83706684c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b06684c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x3706684c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x1d83706684c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0cd),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x1dc3786784e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b86784e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x3786784e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x1dc3786784e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0cf),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 108, 98, 122, 74, 42]), 0xf41b03544a054),
((.low 106 [105, 108, 110, 98, 74, 42]), 0xdc1b03544a054),
((.low 106 [105, 108, 110, 98, 122, 42]), 0xf41b83606a854),
((.cycle [106, 108, 110, 112]), 0x3746c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.low 107 [105, 111, 99, 123, 75, 43]), 0xf61bc35c4b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0xf61b035c4b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0xde1b035c4b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0xf61bc3606b856),
((.low 107 [108, 105, 111, 99, 123, 75]), 0xf61bc3606b896),
((.cycle [107, 108, 111, 112]), 0x37c6c8d7),
((.cycle [107, 108, 123, 124]), 0x3dc6c8d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 124]), 0x3646b8d5),
((.up 108 [107, 106, 124]), 0x3646b8d5),
((.up 108 [107, 112, 124]), 0x6c8d7),
((.up 108 [107, 112, 76]), 0x3646b899),
((.up 108 [107, 112, 76]), 0x3646b899),
((.up 108 [106, 112, 100]), 0x3646a8c9),
((.up 108 [106, 112, 124]), 0x6c8d5),
((.up 108 [106, 112, 76]), 0x3646a899),
((.up 108 [106, 112, 100]), 0x3646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 112, 76]), 0x3646a899),
((.up 108 [106, 124, 44]), 0x3646a859),
((.up 108 [112, 100, 124]), 0x6c8c9),
((.up 108 [112, 100, 76]), 0x36464899),
((.up 108 [112, 124, 76]), 0x6c899),
((.up 108 [112, 124, 44]), 0x6c859),
((.up 108 [112, 100, 76]), 0x36464899),
((.up 108 [124, 76, 44]), 0x3644c859),
((.up 109 [110, 111, 77]), 0x37c6e8db),
((.up 110 [109, 112, 106]), 0x3746d8d5),
((.up 110 [109, 112, 102]), 0x3746d8cd),
((.up 110 [109, 112, 126]), 0x3f46e8db),
((.up 110 [112, 106, 102]), 0x3746a8cd),
((.up 110 [112, 106, 126]), 0x3f46e8d5),
((.up 110 [112, 106, 78]), 0x3746a89d),
((.up 110 [112, 106, 46]), 0x3746a85d),
((.up 110 [112, 102, 126]), 0x3f46e8cd),
((.up 110 [112, 102, 78]), 0x3746689d),
((.up 110 [112, 126, 78]), 0x3f46e89d),
((.up 110 [112, 126, 46]), 0x3f46e85d),
((.up 110 [106, 102, 46]), 0x1ba3546685d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 110 [106, 126, 46]), 0x1fa3746a85d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.up 111 [112, 109, 107]), 0x37c6d8d7),
((.up 111 [112, 109, 103]), 0x37c6d8cf),
((.up 111 [112, 109, 127]), 0x3fc6f8db),
((.up 111 [112, 107, 103]), 0x37c6b8cf),
((.up 111 [112, 107, 127]), 0x3fc6f8d7),
((.up 111 [112, 107, 79]), 0x37c6b89f),
((.up 111 [112, 107, 47]), 0x37c6b85f),
((.up 111 [112, 103, 127]), 0x3fc6f8cf),
((.up 111 [112, 103, 79]), 0x37c6789f),
((.up 111 [112, 103, 47]), 0x37c6785f),
((.up 111 [112, 127, 79]), 0x3fc6f89f),
((.up 111 [112, 127, 47]), 0x3fc6f85f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 112 [111, 110, 108]), 0x37c6e8d9),
((.up 112 [111, 110, 128]), 0x4046f8dd),
((.up 112 [111, 110, 48]), 0x37c6e861),
((.up 112 [110, 128, 48]), 0x4046e861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x2003706c060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x2003786c060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x2003786e060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x1bc3706c060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x1001bc3706c060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x2003786e0d8),
((.up 116 [120, 124, 100]), 0x3c4748c9),
((.up 116 [120, 124, 84]), 0x3c4748a9),
((.up 116 [120, 124, 52]), 0x3c474869),
((.up 116 [124, 100, 84]), 0x3a4648a9),
((.up 116 [124, 100, 52]), 0x3a464869),
((.up 116 [124, 84, 52]), 0x3a454869),
((.low 116 [115, 114, 120, 100, 84, 52]), 0xf01d232054068)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 120, 114, 126, 86, 54]), 0xfc1e03b45606c),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0xfe1de3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0xfe1e03bc5706e),
((.up 120 [119, 118, 88]), 0x3c4778ed),
((.up 120 [119, 116, 88]), 0x3c4778e9),
((.up 120 [119, 88, 56]), 0x3c477871),
((.up 120 [118, 116, 88]), 0x3c4768e9),
((.up 120 [116, 88, 56]), 0x3c474871),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x800f11dc3b074070),
((.up 122 [124, 126, 106]), 0x3f47a8d5),
((.up 122 [124, 126, 90]), 0x3f47a8b5),
((.up 122 [124, 126, 58]), 0x3f47a875),
((.up 122 [124, 106, 90]), 0x3d46a8b5),
((.up 122 [124, 106, 58]), 0x3d46a875),
((.up 123 [124, 127, 107]), 0x3fc7b8d7),
((.up 123 [124, 127, 91]), 0x3fc7b8b7),
((.up 123 [124, 127, 59]), 0x3fc7b877),
((.up 123 [124, 107, 91]), 0x3dc6b8b7),
((.up 123 [124, 107, 59]), 0x3dc6b877)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 123 [124, 91, 59]), 0x3dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 124 [123, 122, 128]), 0x4047b8f5),
((.up 124 [123, 122, 116]), 0x3dc7a8e9),
((.up 124 [123, 122, 92]), 0x3dc7a8b9),
((.up 124 [123, 122, 60]), 0x3dc7a879),
((.up 124 [123, 128, 116]), 0x4047b8e9),
((.up 124 [123, 116, 92]), 0x3dc748b9),
((.up 124 [122, 128, 116]), 0x4047a8e9),
((.up 124 [122, 128, 60]), 0x4047a879),
((.up 124 [122, 116, 92]), 0x3d4748b9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x800f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x800f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x7b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x800f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x800f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x800f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x800f61e83a06c0b8),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.low 125 [126, 121, 117, 109, 93, 61]), 0xfc1f63685d07a),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.up 128 [127, 126, 112]), 0x4047f8fd),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x4047f8f1),
((.up 128 [127, 124, 112]), 0x808ff)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 128 [127, 124, 96]), 0x4047f8c1),
((.up 128 [127, 124, 120]), 0x4047f8f1),
((.up 128 [127, 124, 96]), 0x4047f8c1),
((.up 128 [126, 120, 112]), 0x4047e8f1),
((.up 128 [126, 124, 112]), 0x808fd),
((.up 128 [126, 124, 96]), 0x4047e8c1),
((.up 128 [126, 120, 112]), 0x4047e8f1),
((.up 128 [126, 124, 96]), 0x4047e8c1),
((.up 128 [124, 120, 112]), 0x808f1),
((.up 128 [124, 120, 64]), 0x40478881),
((.up 128 [124, 112, 96]), 0x808c1),
((.up 128 [124, 112, 64]), 0x80881),
((.up 128 [124, 96, 64]), 0x40460881),
((.up 128 [120, 112, 96]), 0x404788c1),
((.nth 10 42 59), 0xd712e1e42b817),
((.nth 11 19 62), 0xff1522643f829),
((.nth 11 26 47), 0x16e26430837),
((.nth 11 31 35), 0xc918226424841),
((.nth 11 31 42), 0xd71822642b841),
((.nth 11 31 47), 0x18226430841),
((.nth 11 31 59), 0x1822643c841),
((.nth 11 35 37), 0xcd19226426849),
((.nth 11 35 47), 0x19226430849),
((.nth 11 35 59), 0x1922643c849),
((.nth 11 42 47), 0x1ae26430857),
((.nth 11 42 59), 0x1ae2643c857),
((.nth 11 47 55), 0x1e226438861),
((.nth 11 47 59), 0x2643c861),
((.nth 26 31 42), 0x6b8c116e15c20837),
((.nth 26 42 59), 0xd716e1e42b837),
((.nth 26 47 59), 0x16e1e430837),
((.nth 31 35 37), 0x668c918213424841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.nth 31 35 47), 0xc918218424841),
((.nth 31 35 55), 0x788c91821c424841),
((.nth 31 35 58), 0x7b8c91821dc24841),
((.nth 31 47 54), 0xef1821bc30841),
((.nth 35 47 59), 0x1921e430849),
((.nth 35 55 59), 0xf11921e438849),
((.nth 42 47 59), 0x1ae1e430857),
((.nth 42 59 60), 0xfb1ae1ec3c857),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 37 0 41 0), 0x1a83302a04c),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.pair 38 0 42 0), 0x1ac3382b04e),
((.pair 41 0 61 0), 0x1f83503e054),
((.hole 1), 0x102004),
((.firstc true 0 1), 0x295205)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.hole 2), 0x103006),
((.stayc true 1 1), 0x29f52b),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.incc true 2 2 4), 0x2aa53f),
((.incc true 2 3 4), 0x2ab541),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.incc true 4 3 8), 0x2bf569),
((.incc true 4 4 8), 0x2c056b),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.incc true 8 5 16), 0x2e95bd),
((.incc true 8 6 16), 0x2ea5bf),
((.incc true 8 7 16), 0x2eb5c1),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.hole 49), 0x132064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x133066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x13506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x397a6b),
((.stayc true 27 9), 0x3ab743),
((.hole 56), 0x139072),
((.incc true 28 10 56), 0x3aba73)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows : List C6Projection.Row := ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) ((rows9 ++ rows10) ++ (rows11 ++ rows12)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ rows12) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK)))) (C6Projection.checkJoin cut ((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))) (C6Projection.checkJoin cut (rows13 ++ (rows14 ++ rows15)) ((rows16 ++ rows17) ++ (rows18 ++ rows19)) (C6Projection.checkJoin cut rows13 (rows14 ++ rows15) rows13OK (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK)) (C6Projection.checkJoin cut (rows16 ++ rows17) (rows18 ++ rows19) (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK) (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK))) (C6Projection.checkJoin cut (rows20 ++ (rows21 ++ rows22)) ((rows23 ++ rows24) ++ (rows25 ++ rows26)) (C6Projection.checkJoin cut rows20 (rows21 ++ rows22) rows20OK (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK)) (C6Projection.checkJoin cut (rows23 ++ rows24) (rows25 ++ rows26) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK) (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsWords : rows.map Prod.snd = rootWords := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  rw [rowsWords] at r
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 10 rootWords (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 15 good prog cert
  simp at hi
end C6R7OldProjected
open C6R7OldProjected

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem exactOldStore7Part2 : ∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([662247732249915130834586356385012797448 ] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  intro h4 h5 h9 h12 h66 h67 h69 h73 h88 h97 h112 h124
  have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
  have m5 : Higher.Six.model (C6Projection.ofZ z) d' w' 5 = false := Bool.eq_false_iff.mpr (fun e => h5 ((C6Projection.modelSeenZ z d' w' 5 (by decide)).mp e))
  have m9 : Higher.Six.model (C6Projection.ofZ z) d' w' 9 = false := Bool.eq_false_iff.mpr (fun e => h9 ((C6Projection.modelSeenZ z d' w' 9 (by decide)).mp e))
  have m12 : Higher.Six.model (C6Projection.ofZ z) d' w' 12 = true := (C6Projection.modelSeenZ z d' w' 12 (by decide)).mpr h12
  have m66 : Higher.Six.model (C6Projection.ofZ z) d' w' 66 = false := Bool.eq_false_iff.mpr (fun e => h66 ((C6Projection.modelSeenZ z d' w' 66 (by decide)).mp e))
  have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := Bool.eq_false_iff.mpr (fun e => h67 ((C6Projection.modelSeenZ z d' w' 67 (by decide)).mp e))
  have m69 : Higher.Six.model (C6Projection.ofZ z) d' w' 69 = false := Bool.eq_false_iff.mpr (fun e => h69 ((C6Projection.modelSeenZ z d' w' 69 (by decide)).mp e))
  have m73 : Higher.Six.model (C6Projection.ofZ z) d' w' 73 = false := Bool.eq_false_iff.mpr (fun e => h73 ((C6Projection.modelSeenZ z d' w' 73 (by decide)).mp e))
  have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = true := (C6Projection.modelSeenZ z d' w' 88 (by decide)).mpr h88
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
  have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
  have u0 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule0.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule0 unitGood0)
    intro k hk
    simp at hk
  rw [unitPrune0] at u0
  have m1 : Higher.Six.model (C6Projection.ofZ z) d' w' 1 = true := by simpa using C6Projection.satPow u0
  have u1 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule1.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule1 unitGood1)
    intro k hk
    simp at hk
  rw [unitPrune1] at u1
  have m65 : Higher.Six.model (C6Projection.ofZ z) d' w' 65 = true := by simpa using C6Projection.satPow u1
  have u2 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule2.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule2 unitGood2)
    intro k hk
    simp at hk
  rw [unitPrune2] at u2
  have m13 : Higher.Six.model (C6Projection.ofZ z) d' w' 13 = true := by simpa using C6Projection.satPow u2
  have u3 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule3.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule3 unitGood3)
    intro k hk
    simp at hk
  rw [unitPrune3] at u3
  have m77 : Higher.Six.model (C6Projection.ofZ z) d' w' 77 = true := by simpa using C6Projection.satPow u3
  have u4 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule4.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule4 unitGood4)
    intro k hk
    simp at hk
  rw [unitPrune4] at u4
  have m49 : Higher.Six.model (C6Projection.ofZ z) d' w' 49 = true := by simpa using C6Projection.satPow u4
  have u5 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule5.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule5 unitGood5)
    intro k hk
    simp at hk
  rw [unitPrune5] at u5
  have m113 : Higher.Six.model (C6Projection.ofZ z) d' w' 113 = true := by simpa using C6Projection.satPow u5
  have u6 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule6.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule6 unitGood6)
    intro k hk
    simp at hk
  rw [unitPrune6] at u6
  have m8 : Higher.Six.model (C6Projection.ofZ z) d' w' 8 = true := by simpa using C6Projection.satPow u6
  have u7 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule7.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule7 unitGood7)
    intro k hk
    simp at hk
  rw [unitPrune7] at u7
  have m72 : Higher.Six.model (C6Projection.ofZ z) d' w' 72 = true := by simpa using C6Projection.satPow u7
  have u8 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule8.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule8 unitGood8)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune8] at u8
  have m33 : Higher.Six.model (C6Projection.ofZ z) d' w' 33 = false := by simpa using C6Projection.satPow u8
  have u9 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule9.val 0x200000002000000000000000000000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule9 unitGood9)
    intro k hk
    change (0x200000002000000000000000000000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x200000002000000000000000000000000000000020000 : Nat) = (2^17) ||| ((2^145) ||| ((2^177))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m72,m88]
  rw [unitPrune9] at u9
  have m24 : Higher.Six.model (C6Projection.ofZ z) d' w' 24 = false := by simpa using C6Projection.satPow u9
  have u10 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule10.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule10 unitGood10)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune10] at u10
  have m81 : Higher.Six.model (C6Projection.ofZ z) d' w' 81 = false := by simpa using C6Projection.satPow u10
  have u11 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule11.val 0x200000002000000000000000000000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule11 unitGood11)
    intro k hk
    change (0x200000002000000000000000000000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x200000002000000000000000000000000000000020000 : Nat) = (2^17) ||| ((2^145) ||| ((2^177))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m72,m88]
  rw [unitPrune11] at u11
  have m71 : Higher.Six.model (C6Projection.ofZ z) d' w' 71 = false := by simpa using C6Projection.satPow u11
  have u12 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule12.val 0x200000002000000000000000000000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule12 unitGood12)
    intro k hk
    change (0x200000002000000000000000000000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x200000002000000000000000000000000000000020000 : Nat) = (2^17) ||| ((2^145) ||| ((2^177))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m72,m88]
  rw [unitPrune12] at u12
  have m70 : Higher.Six.model (C6Projection.ofZ z) d' w' 70 = false := by simpa using C6Projection.satPow u12
  have u13 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule13.val 0x200000002000000000000000000000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule13 unitGood13)
    intro k hk
    change (0x200000002000000000000000000000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x200000002000000000000000000000000000000020000 : Nat) = (2^17) ||| ((2^145) ||| ((2^177))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m72,m88]
  rw [unitPrune13] at u13
  have m68 : Higher.Six.model (C6Projection.ofZ z) d' w' 68 = false := by simpa using C6Projection.satPow u13
  have u14 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule14.val 0x200000002000000000000000000000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule14 unitGood14)
    intro k hk
    change (0x200000002000000000000000000000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x200000002000000000000000000000000000000020000 : Nat) = (2^17) ||| ((2^145) ||| ((2^177))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m72,m88]
  rw [unitPrune14] at u14
  have m80 : Higher.Six.model (C6Projection.ofZ z) d' w' 80 = false := by simpa using C6Projection.satPow u14
  have u15 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule15.val 0x200000002000000000000000000000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule15 unitGood15)
    intro k hk
    change (0x200000002000000000000000000000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x200000002000000000000000000000000000000020000 : Nat) = (2^17) ||| ((2^145) ||| ((2^177))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m72,m88]
  rw [unitPrune15] at u15
  have m104 : Higher.Six.model (C6Projection.ofZ z) d' w' 104 = false := by simpa using C6Projection.satPow u15
  have u16 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule16.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule16 unitGood16)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune16] at u16
  have m98 : Higher.Six.model (C6Projection.ofZ z) d' w' 98 = false := by simpa using C6Projection.satPow u16
  have u17 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule17.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule17 unitGood17)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune17] at u17
  have m99 : Higher.Six.model (C6Projection.ofZ z) d' w' 99 = false := by simpa using C6Projection.satPow u17
  have u18 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule18.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule18 unitGood18)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune18] at u18
  have m101 : Higher.Six.model (C6Projection.ofZ z) d' w' 101 = false := by simpa using C6Projection.satPow u18
  have u19 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule19.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule19 unitGood19)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune19] at u19
  have m105 : Higher.Six.model (C6Projection.ofZ z) d' w' 105 = false := by simpa using C6Projection.satPow u19
  have u20 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule20.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule20 unitGood20)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune20] at u20
  have m114 : Higher.Six.model (C6Projection.ofZ z) d' w' 114 = false := by simpa using C6Projection.satPow u20
  have u21 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule21.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule21 unitGood21)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune21] at u21
  have m115 : Higher.Six.model (C6Projection.ofZ z) d' w' 115 = false := by simpa using C6Projection.satPow u21
  have u22 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule22.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule22 unitGood22)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune22] at u22
  have m117 : Higher.Six.model (C6Projection.ofZ z) d' w' 117 = false := by simpa using C6Projection.satPow u22
  have u23 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule23.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule23 unitGood23)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune23] at u23
  have m121 : Higher.Six.model (C6Projection.ofZ z) d' w' 121 = false := by simpa using C6Projection.satPow u23
  have u24 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule24.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule24 unitGood24)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune24] at u24
  have m17 : Higher.Six.model (C6Projection.ofZ z) d' w' 17 = false := by simpa using C6Projection.satPow u24
  have u25 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule25.val 0x40000000000000000000000000000000400) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule25 unitGood25)
    intro k hk
    change (0x40000000000000000000000000000000400 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000400 : Nat) = (2^10) ||| ((2^138)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m5,m69]
  rw [unitPrune25] at u25
  have m261 : Higher.Six.model (C6Projection.ofZ z) d' w' 261 = true := by simpa using C6Projection.satPow u25
  have u26 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule26.val 0x4000000000000000000000000000000040000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule26 unitGood26)
    intro k hk
    change (0x4000000000000000000000000000000040000 : Nat).testBit k = true at hk
    rw [show (0x4000000000000000000000000000000040000 : Nat) = (2^18) ||| ((2^146)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m9,m73]
  rw [unitPrune26] at u26
  have m265 : Higher.Six.model (C6Projection.ofZ z) d' w' 265 = true := by simpa using C6Projection.satPow u26
  have u27 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule27.val 0x40000000000000000000000000000000400000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule27 unitGood27)
    intro k hk
    change (0x40000000000000000000000000000000400000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000400000000 : Nat) = (2^34) ||| ((2^162)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m17,m81]
  rw [unitPrune27] at u27
  have m273 : Higher.Six.model (C6Projection.ofZ z) d' w' 273 = true := by simpa using C6Projection.satPow u27
  have u28 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule28.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule28 unitGood28)
    intro k hk
    simp at hk
  rw [unitPrune28] at u28
  have m980 : Higher.Six.model (C6Projection.ofZ z) d' w' 980 = false := by simpa using C6Projection.satPow u28
  have u29 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule29.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule29 unitGood29)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1960) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m980]
  rw [unitPrune29] at u29
  have m970 : Higher.Six.model (C6Projection.ofZ z) d' w' 970 = false := by simpa using C6Projection.satPow u29
  have u30 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule30.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule30 unitGood30)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1940) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m970]
  rw [unitPrune30] at u30
  have m960 : Higher.Six.model (C6Projection.ofZ z) d' w' 960 = false := by simpa using C6Projection.satPow u30
  have u31 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule31.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule31 unitGood31)
    intro k hk
    change (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1920) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m960]
  rw [unitPrune31] at u31
  have m950 : Higher.Six.model (C6Projection.ofZ z) d' w' 950 = false := by simpa using C6Projection.satPow u31
  have u32 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule32.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule32 unitGood32)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1900) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m950]
  rw [unitPrune32] at u32
  have m940 : Higher.Six.model (C6Projection.ofZ z) d' w' 940 = false := by simpa using C6Projection.satPow u32
  have u33 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule33.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule33 unitGood33)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1880) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m940]
  rw [unitPrune33] at u33
  have m930 : Higher.Six.model (C6Projection.ofZ z) d' w' 930 = false := by simpa using C6Projection.satPow u33
  apply C6R7OldProjected.close hs hc sub
  intro k hk
  change (0x10000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000204045a0005045800020005080655580000000800000004000100040a060508 : Nat).testBit k = true at hk
  rw [show (0x10000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080008080000000000000000000000000000000000000000000000000000000000000000000204045a0005045800020005080655580000000800000004000100040a060508 : Nat) = (2^3) ||| ((2^8) ||| ((2^10) ||| ((2^17) ||| ((2^18) ||| ((2^25) ||| ((2^27) ||| ((2^34) ||| ((2^48) ||| ((2^66) ||| ((2^99) ||| ((2^131) ||| ((2^132) ||| ((2^134) ||| ((2^136) ||| ((2^138) ||| ((2^140) ||| ((2^142) ||| ((2^145) ||| ((2^146) ||| ((2^155) ||| ((2^160) ||| ((2^162) ||| ((2^177) ||| ((2^195) ||| ((2^196) ||| ((2^198) ||| ((2^202) ||| ((2^208) ||| ((2^210) ||| ((2^225) ||| ((2^227) ||| ((2^228) ||| ((2^230) ||| ((2^234) ||| ((2^242) ||| ((2^249) ||| ((2^523) ||| ((2^531) ||| ((2^547) ||| ((2^1860) ||| ((2^1880) ||| ((2^1900) ||| ((2^1920) ||| ((2^1940) ||| ((2^1960)))))))))))))))))))))))))))))))))))))))))))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m1,m4,m5,m8,m9,m12,m13,m17,m24,m33,m49,m65,m66,m67,m68,m69,m70,m71,m72,m73,m77,m80,m81,m88,m97,m98,m99,m101,m104,m105,m112,m113,m114,m115,m117,m121,m124,m261,m265,m273,m930,m940,m950,m960,m970,m980]

#print axioms exactOldStore7Part2
